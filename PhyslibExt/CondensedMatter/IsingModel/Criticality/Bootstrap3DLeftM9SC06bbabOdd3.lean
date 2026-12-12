/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06bbabCore

/-!
# Mixed Odd Chunk 3 for `[0.516875,0.517]x[1.377,1.37725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9sc_06bbab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_06bbab_od3_0 :
    m9sc_06bbab_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_1 :
    m9sc_06bbab_odBoxOk 3
      ⟨257, 259, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_2 :
    m9sc_06bbab_odBoxOk 3
      ⟨259, 261, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_3 :
    m9sc_06bbab_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_4 :
    m9sc_06bbab_odBoxOk 3
      ⟨263, 265, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_5 :
    m9sc_06bbab_odBoxOk 3
      ⟨265, 267, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_6 :
    m9sc_06bbab_odBoxOk 3
      ⟨267, 269, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_7 :
    m9sc_06bbab_odBoxOk 3
      ⟨269, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_8 :
    m9sc_06bbab_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_9 :
    m9sc_06bbab_odBoxOk 3
      ⟨273, 275, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_10 :
    m9sc_06bbab_odBoxOk 3
      ⟨275, 277, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_11 :
    m9sc_06bbab_odBoxOk 3
      ⟨277, 278, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_12 :
    m9sc_06bbab_odBoxOk 3
      ⟨278, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_13 :
    m9sc_06bbab_odBoxOk 3
      ⟨279, 280, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_14 :
    m9sc_06bbab_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_15 :
    m9sc_06bbab_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_16 :
    m9sc_06bbab_odBoxOk 3
      ⟨282, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_17 :
    m9sc_06bbab_odBoxOk 3
      ⟨283, 284, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_18 :
    m9sc_06bbab_odBoxOk 3
      ⟨284, 285, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_19 :
    m9sc_06bbab_odBoxOk 3
      ⟨285, 286, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_20 :
    m9sc_06bbab_odBoxOk 3
      ⟨286, 287, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_21 :
    m9sc_06bbab_odBoxOk 3
      ⟨574, 575, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_22 :
    m9sc_06bbab_odBoxOk 3
      ⟨575, 576, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_23 :
    m9sc_06bbab_odBoxOk 3
      ⟨576, 577, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_24 :
    m9sc_06bbab_odBoxOk 3
      ⟨577, 578, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_25 :
    m9sc_06bbab_odBoxOk 3
      ⟨1156, 1157, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_26 :
    m9sc_06bbab_odBoxOk 3
      ⟨1157, 1158, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_27 :
    m9sc_06bbab_odBoxOk 3
      ⟨1158, 1159, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_28 :
    m9sc_06bbab_odBoxOk 3
      ⟨1159, 1160, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_29 :
    m9sc_06bbab_odBoxOk 3
      ⟨1160, 1161, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_30 :
    m9sc_06bbab_odBoxOk 3
      ⟨1161, 1162, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_31 :
    m9sc_06bbab_odBoxOk 3
      ⟨1162, 1163, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_32 :
    m9sc_06bbab_odBoxOk 3
      ⟨1163, 1164, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_33 :
    m9sc_06bbab_odBoxOk 3
      ⟨1164, 1165, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_34 :
    m9sc_06bbab_odBoxOk 3
      ⟨1165, 1166, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_35 :
    m9sc_06bbab_odBoxOk 3
      ⟨1166, 1167, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_36 :
    m9sc_06bbab_odBoxOk 3
      ⟨1167, 1168, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_37 :
    m9sc_06bbab_odBoxOk 3
      ⟨1168, 1169, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_38 :
    m9sc_06bbab_odBoxOk 3
      ⟨2338, 2339, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_39 :
    m9sc_06bbab_odBoxOk 3
      ⟨2339, 2340, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_40 :
    m9sc_06bbab_odBoxOk 3
      ⟨2340, 2341, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_41 :
    m9sc_06bbab_odBoxOk 3
      ⟨2341, 2342, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_42 :
    m9sc_06bbab_odBoxOk 3
      ⟨2342, 2343, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_43 :
    m9sc_06bbab_odBoxOk 3
      ⟨2343, 2344, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_44 :
    m9sc_06bbab_odBoxOk 3
      ⟨2344, 2345, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_45 :
    m9sc_06bbab_odBoxOk 3
      ⟨2345, 2346, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_46 :
    m9sc_06bbab_odBoxOk 3
      ⟨2346, 2347, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_47 :
    m9sc_06bbab_odBoxOk 3
      ⟨2347, 2348, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_48 :
    m9sc_06bbab_odBoxOk 3
      ⟨2348, 2349, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_49 :
    m9sc_06bbab_odBoxOk 3
      ⟨2349, 2350, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_50 :
    m9sc_06bbab_odBoxOk 3
      ⟨2350, 2351, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_51 :
    m9sc_06bbab_odBoxOk 3
      ⟨2351, 2352, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_52 :
    m9sc_06bbab_odBoxOk 3
      ⟨2352, 2353, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_53 :
    m9sc_06bbab_odBoxOk 3
      ⟨2353, 2354, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_54 :
    m9sc_06bbab_odBoxOk 3
      ⟨2354, 2355, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_55 :
    m9sc_06bbab_odBoxOk 3
      ⟨2355, 2356, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_56 :
    m9sc_06bbab_odBoxOk 3
      ⟨2356, 2357, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_57 :
    m9sc_06bbab_odBoxOk 3
      ⟨2357, 2358, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_58 :
    m9sc_06bbab_odBoxOk 3
      ⟨2358, 2359, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_59 :
    m9sc_06bbab_odBoxOk 3
      ⟨2359, 2360, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_60 :
    m9sc_06bbab_odBoxOk 3
      ⟨2360, 2361, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_61 :
    m9sc_06bbab_odBoxOk 3
      ⟨2361, 2362, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_62 :
    m9sc_06bbab_odBoxOk 3
      ⟨2362, 2363, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_63 :
    m9sc_06bbab_odBoxOk 3
      ⟨2363, 2365, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_64 :
    m9sc_06bbab_odBoxOk 3
      ⟨2365, 2367, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_65 :
    m9sc_06bbab_odBoxOk 3
      ⟨2367, 2369, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_66 :
    m9sc_06bbab_odBoxOk 3
      ⟨2369, 2371, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_67 :
    m9sc_06bbab_odBoxOk 3
      ⟨2371, 2373, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_68 :
    m9sc_06bbab_odBoxOk 3
      ⟨2373, 2375, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_69 :
    m9sc_06bbab_odBoxOk 3
      ⟨2375, 2377, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_70 :
    m9sc_06bbab_odBoxOk 3
      ⟨2377, 2379, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_71 :
    m9sc_06bbab_odBoxOk 3
      ⟨2379, 2381, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_72 :
    m9sc_06bbab_odBoxOk 3
      ⟨2381, 2383, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_73 :
    m9sc_06bbab_odBoxOk 3
      ⟨2383, 2385, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_74 :
    m9sc_06bbab_odBoxOk 3
      ⟨2385, 2387, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_75 :
    m9sc_06bbab_odBoxOk 3
      ⟨2387, 2391, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_76 :
    m9sc_06bbab_odBoxOk 3
      ⟨2391, 2395, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_77 :
    m9sc_06bbab_odBoxOk 3
      ⟨2395, 2399, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_78 :
    m9sc_06bbab_odBoxOk 3
      ⟨2399, 2403, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_79 :
    m9sc_06bbab_odBoxOk 3
      ⟨2403, 2407, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_80 :
    m9sc_06bbab_odBoxOk 3
      ⟨2407, 2411, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_81 :
    m9sc_06bbab_odBoxOk 3
      ⟨2411, 2415, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_82 :
    m9sc_06bbab_odBoxOk 3
      ⟨2415, 2419, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_83 :
    m9sc_06bbab_odBoxOk 3
      ⟨2419, 2423, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_84 :
    m9sc_06bbab_odBoxOk 3
      ⟨2423, 2427, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_85 :
    m9sc_06bbab_odBoxOk 3
      ⟨2427, 2431, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_86 :
    m9sc_06bbab_odBoxOk 3
      ⟨2431, 2435, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_87 :
    m9sc_06bbab_odBoxOk 3
      ⟨2435, 2439, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_88 :
    m9sc_06bbab_odBoxOk 3
      ⟨2439, 2443, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_89 :
    m9sc_06bbab_odBoxOk 3
      ⟨2443, 2447, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_90 :
    m9sc_06bbab_odBoxOk 3
      ⟨2447, 2451, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_91 :
    m9sc_06bbab_odBoxOk 3
      ⟨2451, 2455, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_92 :
    m9sc_06bbab_odBoxOk 3
      ⟨2455, 2459, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_93 :
    m9sc_06bbab_odBoxOk 3
      ⟨2459, 2467, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_94 :
    m9sc_06bbab_odBoxOk 3
      ⟨2467, 2475, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_95 :
    m9sc_06bbab_odBoxOk 3
      ⟨2475, 2483, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_96 :
    m9sc_06bbab_odBoxOk 3
      ⟨2483, 2491, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_97 :
    m9sc_06bbab_odBoxOk 3
      ⟨2491, 2499, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_98 :
    m9sc_06bbab_odBoxOk 3
      ⟨2499, 2507, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_99 :
    m9sc_06bbab_odBoxOk 3
      ⟨2507, 2515, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_100 :
    m9sc_06bbab_odBoxOk 3
      ⟨2515, 2523, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_101 :
    m9sc_06bbab_odBoxOk 3
      ⟨2523, 2531, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_102 :
    m9sc_06bbab_odBoxOk 3
      ⟨2531, 2539, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_103 :
    m9sc_06bbab_odBoxOk 3
      ⟨2539, 2547, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_104 :
    m9sc_06bbab_odBoxOk 3
      ⟨2547, 2555, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_105 :
    m9sc_06bbab_odBoxOk 3
      ⟨2555, 2563, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_106 :
    m9sc_06bbab_odBoxOk 3
      ⟨2563, 2571, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_107 :
    m9sc_06bbab_odBoxOk 3
      ⟨2571, 2579, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_108 :
    m9sc_06bbab_odBoxOk 3
      ⟨2579, 2587, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_109 :
    m9sc_06bbab_odBoxOk 3
      ⟨2587, 2595, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_110 :
    m9sc_06bbab_odBoxOk 3
      ⟨2595, 2603, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_111 :
    m9sc_06bbab_odBoxOk 3
      ⟨2603, 2611, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_112 :
    m9sc_06bbab_odBoxOk 3
      ⟨2611, 2619, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_113 :
    m9sc_06bbab_odBoxOk 3
      ⟨2619, 2627, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_114 :
    m9sc_06bbab_odBoxOk 3
      ⟨2627, 2635, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_115 :
    m9sc_06bbab_odBoxOk 3
      ⟨2635, 2643, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_116 :
    m9sc_06bbab_odBoxOk 3
      ⟨2643, 2651, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_117 :
    m9sc_06bbab_odBoxOk 3
      ⟨2651, 2659, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_118 :
    m9sc_06bbab_odBoxOk 3
      ⟨2659, 2667, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_119 :
    m9sc_06bbab_odBoxOk 3
      ⟨2667, 2675, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_120 :
    m9sc_06bbab_odBoxOk 3
      ⟨2675, 2683, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_121 :
    m9sc_06bbab_odBoxOk 3
      ⟨2683, 2691, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_122 :
    m9sc_06bbab_odBoxOk 3
      ⟨2691, 2699, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_123 :
    m9sc_06bbab_odBoxOk 3
      ⟨2699, 2707, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_124 :
    m9sc_06bbab_odBoxOk 3
      ⟨2707, 2715, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_125 :
    m9sc_06bbab_odBoxOk 3
      ⟨2715, 2731, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_126 :
    m9sc_06bbab_odBoxOk 3
      ⟨2731, 2747, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_127 :
    m9sc_06bbab_odBoxOk 3
      ⟨2747, 2763, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_128 :
    m9sc_06bbab_odBoxOk 3
      ⟨2763, 2779, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_129 :
    m9sc_06bbab_odBoxOk 3
      ⟨2779, 2795, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_130 :
    m9sc_06bbab_odBoxOk 3
      ⟨2795, 2811, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_131 :
    m9sc_06bbab_odBoxOk 3
      ⟨2811, 2827, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_132 :
    m9sc_06bbab_odBoxOk 3
      ⟨2827, 2843, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_133 :
    m9sc_06bbab_odBoxOk 3
      ⟨2843, 2859, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_134 :
    m9sc_06bbab_odBoxOk 3
      ⟨2859, 2875, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_135 :
    m9sc_06bbab_odBoxOk 3
      ⟨2875, 2891, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_136 :
    m9sc_06bbab_odBoxOk 3
      ⟨2891, 2907, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_137 :
    m9sc_06bbab_odBoxOk 3
      ⟨2907, 2923, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_138 :
    m9sc_06bbab_odBoxOk 3
      ⟨2923, 2939, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_139 :
    m9sc_06bbab_odBoxOk 3
      ⟨2939, 2971, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_140 :
    m9sc_06bbab_odBoxOk 3
      ⟨2971, 3003, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_141 :
    m9sc_06bbab_odBoxOk 3
      ⟨3003, 3035, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_142 :
    m9sc_06bbab_odBoxOk 3
      ⟨3035, 3067, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_143 :
    m9sc_06bbab_odBoxOk 3
      ⟨3067, 3099, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_144 :
    m9sc_06bbab_odBoxOk 3
      ⟨3099, 3131, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_145 :
    m9sc_06bbab_odBoxOk 3
      ⟨3131, 3163, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_146 :
    m9sc_06bbab_odBoxOk 3
      ⟨3163, 3195, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_147 :
    m9sc_06bbab_odBoxOk 3
      ⟨3195, 3227, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_148 :
    m9sc_06bbab_odBoxOk 3
      ⟨3227, 3259, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_149 :
    m9sc_06bbab_odBoxOk 3
      ⟨3259, 3291, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_150 :
    m9sc_06bbab_odBoxOk 3
      ⟨3291, 3323, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_151 :
    m9sc_06bbab_odBoxOk 3
      ⟨3323, 3387, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_152 :
    m9sc_06bbab_odBoxOk 3
      ⟨3387, 3451, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_153 :
    m9sc_06bbab_odBoxOk 3
      ⟨3451, 3515, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_154 :
    m9sc_06bbab_odBoxOk 3
      ⟨3515, 3579, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_155 :
    m9sc_06bbab_odBoxOk 3
      ⟨3579, 3643, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_156 :
    m9sc_06bbab_odBoxOk 3
      ⟨3643, 3707, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_157 :
    m9sc_06bbab_odBoxOk 3
      ⟨3707, 3771, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_158 :
    m9sc_06bbab_odBoxOk 3
      ⟨3771, 3835, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_159 :
    m9sc_06bbab_odBoxOk 3
      ⟨3835, 3899, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_160 :
    m9sc_06bbab_odBoxOk 3
      ⟨3899, 3963, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_161 :
    m9sc_06bbab_odBoxOk 3
      ⟨3963, 4027, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_162 :
    m9sc_06bbab_odBoxOk 3
      ⟨4027, 4091, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_163 :
    m9sc_06bbab_odBoxOk 3
      ⟨4091, 4155, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_164 :
    m9sc_06bbab_odBoxOk 3
      ⟨4155, 4219, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_165 :
    m9sc_06bbab_odBoxOk 3
      ⟨4219, 4283, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_166 :
    m9sc_06bbab_odBoxOk 3
      ⟨4283, 4347, 512, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_167 :
    m9sc_06bbab_odBoxOk 3
      ⟨4347, 4411, 512, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_168 :
    m9sc_06bbab_odBoxOk 3
      ⟨4411, 4475, 512, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_169 :
    m9sc_06bbab_odBoxOk 3
      ⟨4475, 4539, 512, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_170 :
    m9sc_06bbab_odBoxOk 3
      ⟨4539, 4667, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_171 :
    m9sc_06bbab_odBoxOk 3
      ⟨4667, 4795, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_172 :
    m9sc_06bbab_odBoxOk 3
      ⟨4795, 4923, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_173 :
    m9sc_06bbab_odBoxOk 3
      ⟨4923, 5051, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_174 :
    m9sc_06bbab_odBoxOk 3
      ⟨5051, 5179, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_175 :
    m9sc_06bbab_odBoxOk 3
      ⟨5179, 5307, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_176 :
    m9sc_06bbab_odBoxOk 3
      ⟨5307, 5435, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_177 :
    m9sc_06bbab_odBoxOk 3
      ⟨5435, 5563, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_178 :
    m9sc_06bbab_odBoxOk 3
      ⟨5563, 5691, 512, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_179 :
    m9sc_06bbab_odBoxOk 3
      ⟨5691, 5819, 512, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_180 :
    m9sc_06bbab_odBoxOk 3
      ⟨5819, 5947, 512, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_181 :
    m9sc_06bbab_odBoxOk 3
      ⟨5947, 6075, 512, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_182 :
    m9sc_06bbab_odBoxOk 3
      ⟨6075, 6203, 512, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_183 :
    m9sc_06bbab_odBoxOk 3
      ⟨6203, 6331, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_184 :
    m9sc_06bbab_odBoxOk 3
      ⟨6331, 6459, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_185 :
    m9sc_06bbab_odBoxOk 3
      ⟨6459, 6587, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_186 :
    m9sc_06bbab_odBoxOk 3
      ⟨6587, 6715, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_187 :
    m9sc_06bbab_odBoxOk 3
      ⟨6715, 6843, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_188 :
    m9sc_06bbab_odBoxOk 3
      ⟨6843, 6971, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_189 :
    m9sc_06bbab_odBoxOk 3
      ⟨6971, 7099, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_190 :
    m9sc_06bbab_odBoxOk 3
      ⟨7099, 7227, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_191 :
    m9sc_06bbab_odBoxOk 3
      ⟨7227, 7355, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_192 :
    m9sc_06bbab_odBoxOk 3
      ⟨7355, 7483, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_193 :
    m9sc_06bbab_odBoxOk 3
      ⟨7483, 7611, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_194 :
    m9sc_06bbab_odBoxOk 3
      ⟨7611, 7739, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_195 :
    m9sc_06bbab_odBoxOk 3
      ⟨7739, 7867, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_196 :
    m9sc_06bbab_odBoxOk 3
      ⟨7867, 7995, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_197 :
    m9sc_06bbab_odBoxOk 3
      ⟨7995, 8123, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_198 :
    m9sc_06bbab_odBoxOk 3
      ⟨8123, 8379, 512, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_199 :
    m9sc_06bbab_odBoxOk 3
      ⟨8379, 8635, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_200 :
    m9sc_06bbab_odBoxOk 3
      ⟨8635, 8891, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_201 :
    m9sc_06bbab_odBoxOk 3
      ⟨8891, 9147, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_202 :
    m9sc_06bbab_odBoxOk 3
      ⟨9147, 9403, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_203 :
    m9sc_06bbab_odBoxOk 3
      ⟨9403, 9659, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_204 :
    m9sc_06bbab_odBoxOk 3
      ⟨9659, 9915, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_205 :
    m9sc_06bbab_odBoxOk 3
      ⟨9915, 10171, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_206 :
    m9sc_06bbab_odBoxOk 3
      ⟨10171, 10427, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_207 :
    m9sc_06bbab_odBoxOk 3
      ⟨10427, 10683, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_208 :
    m9sc_06bbab_odBoxOk 3
      ⟨10683, 10939, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_209 :
    m9sc_06bbab_odBoxOk 3
      ⟨10939, 11195, 512, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_210 :
    m9sc_06bbab_odBoxOk 3
      ⟨11195, 11451, 512, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_211 :
    m9sc_06bbab_odBoxOk 3
      ⟨11451, 11707, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_212 :
    m9sc_06bbab_odBoxOk 3
      ⟨11707, 12219, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_213 :
    m9sc_06bbab_odBoxOk 3
      ⟨12219, 12731, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_214 :
    m9sc_06bbab_odBoxOk 3
      ⟨12731, 13243, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_215 :
    m9sc_06bbab_odBoxOk 3
      ⟨13243, 13755, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_216 :
    m9sc_06bbab_odBoxOk 3
      ⟨13755, 14267, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_217 :
    m9sc_06bbab_odBoxOk 3
      ⟨14267, 14779, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_218 :
    m9sc_06bbab_odBoxOk 3
      ⟨14779, 15291, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_219 :
    m9sc_06bbab_odBoxOk 3
      ⟨15291, 15803, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_220 :
    m9sc_06bbab_odBoxOk 3
      ⟨15803, 16315, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_221 :
    m9sc_06bbab_odBoxOk 3
      ⟨16315, 16827, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_222 :
    m9sc_06bbab_odBoxOk 3
      ⟨16827, 17339, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_223 :
    m9sc_06bbab_odBoxOk 3
      ⟨17339, 17851, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_224 :
    m9sc_06bbab_odBoxOk 3
      ⟨17851, 18875, 512, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_225 :
    m9sc_06bbab_odBoxOk 3
      ⟨18875, 19899, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_226 :
    m9sc_06bbab_odBoxOk 3
      ⟨19899, 20923, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_227 :
    m9sc_06bbab_odBoxOk 3
      ⟨20923, 21947, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_228 :
    m9sc_06bbab_odBoxOk 3
      ⟨21947, 22971, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_229 :
    m9sc_06bbab_odBoxOk 3
      ⟨45942, 47547, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_230 :
    m9sc_06bbab_odBoxOk 3
      ⟨47547, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 3
      48 1
      2360 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 3
      48 1
      4 1 (m9sc_06bbab_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_59 <|
  hr
private theorem m9sc_06bbab_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 3
      48 1
      2675 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 3
      48 1
      2360 512 (m9sc_06bbab_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_119 <|
  hr
private theorem m9sc_06bbab_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 3
      48 1
      5819 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 3
      48 1
      2675 512 (m9sc_06bbab_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_179 <|
  hr
private theorem m9sc_06bbab_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 3
      48 1
      5819 512 m9sc_06bbab_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od3_230 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sc_06bbab_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 3
      48 1
      4 1 m9sc_06bbab_od3_boxes = true :=
  m9sc_06bbab_od3_ok_s0 <|
  m9sc_06bbab_od3_ok_s1 <|
  m9sc_06bbab_od3_ok_s2 <|
  m9sc_06bbab_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
