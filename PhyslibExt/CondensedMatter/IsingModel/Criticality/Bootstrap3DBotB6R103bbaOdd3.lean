/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103bbaCore

/-!
# Mixed Odd Chunk 3 for `[0.518225,0.5184]x[1.397,1.39725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r1_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_03bba_od3_0 :
    b6r1_03bba_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_1 :
    b6r1_03bba_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_2 :
    b6r1_03bba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_3 :
    b6r1_03bba_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_4 :
    b6r1_03bba_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_5 :
    b6r1_03bba_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_6 :
    b6r1_03bba_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_7 :
    b6r1_03bba_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_8 :
    b6r1_03bba_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_9 :
    b6r1_03bba_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_10 :
    b6r1_03bba_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_11 :
    b6r1_03bba_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_12 :
    b6r1_03bba_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_13 :
    b6r1_03bba_odBoxOk 3
      ⟨141, 142, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_14 :
    b6r1_03bba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_15 :
    b6r1_03bba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_16 :
    b6r1_03bba_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_17 :
    b6r1_03bba_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_18 :
    b6r1_03bba_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_19 :
    b6r1_03bba_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_20 :
    b6r1_03bba_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_21 :
    b6r1_03bba_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_22 :
    b6r1_03bba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_23 :
    b6r1_03bba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_24 :
    b6r1_03bba_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_25 :
    b6r1_03bba_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_26 :
    b6r1_03bba_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_27 :
    b6r1_03bba_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_28 :
    b6r1_03bba_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_29 :
    b6r1_03bba_odBoxOk 3
      ⟨587, 588, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_30 :
    b6r1_03bba_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_31 :
    b6r1_03bba_odBoxOk 3
      ⟨1177, 1178, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_32 :
    b6r1_03bba_odBoxOk 3
      ⟨1178, 1179, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_33 :
    b6r1_03bba_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_34 :
    b6r1_03bba_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_35 :
    b6r1_03bba_odBoxOk 3
      ⟨1181, 1182, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_36 :
    b6r1_03bba_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_37 :
    b6r1_03bba_odBoxOk 3
      ⟨1183, 1184, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_38 :
    b6r1_03bba_odBoxOk 3
      ⟨1184, 1185, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_39 :
    b6r1_03bba_odBoxOk 3
      ⟨1185, 1186, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_40 :
    b6r1_03bba_odBoxOk 3
      ⟨2372, 2373, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_41 :
    b6r1_03bba_odBoxOk 3
      ⟨2373, 2374, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_42 :
    b6r1_03bba_odBoxOk 3
      ⟨2374, 2375, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_43 :
    b6r1_03bba_odBoxOk 3
      ⟨2375, 2376, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_44 :
    b6r1_03bba_odBoxOk 3
      ⟨2376, 2377, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_45 :
    b6r1_03bba_odBoxOk 3
      ⟨2377, 2378, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_46 :
    b6r1_03bba_odBoxOk 3
      ⟨2378, 2379, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_47 :
    b6r1_03bba_odBoxOk 3
      ⟨2379, 2380, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_48 :
    b6r1_03bba_odBoxOk 3
      ⟨2380, 2381, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_49 :
    b6r1_03bba_odBoxOk 3
      ⟨2381, 2382, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_50 :
    b6r1_03bba_odBoxOk 3
      ⟨2382, 2383, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_51 :
    b6r1_03bba_odBoxOk 3
      ⟨2383, 2384, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_52 :
    b6r1_03bba_odBoxOk 3
      ⟨2384, 2385, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_53 :
    b6r1_03bba_odBoxOk 3
      ⟨2385, 2387, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_54 :
    b6r1_03bba_odBoxOk 3
      ⟨2387, 2389, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_55 :
    b6r1_03bba_odBoxOk 3
      ⟨2389, 2391, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_56 :
    b6r1_03bba_odBoxOk 3
      ⟨2391, 2393, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_57 :
    b6r1_03bba_odBoxOk 3
      ⟨2393, 2395, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_58 :
    b6r1_03bba_odBoxOk 3
      ⟨2395, 2397, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_59 :
    b6r1_03bba_odBoxOk 3
      ⟨2397, 2399, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_60 :
    b6r1_03bba_odBoxOk 3
      ⟨2399, 2401, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_61 :
    b6r1_03bba_odBoxOk 3
      ⟨2401, 2403, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_62 :
    b6r1_03bba_odBoxOk 3
      ⟨2403, 2407, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_63 :
    b6r1_03bba_odBoxOk 3
      ⟨2407, 2411, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_64 :
    b6r1_03bba_odBoxOk 3
      ⟨2411, 2415, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_65 :
    b6r1_03bba_odBoxOk 3
      ⟨2415, 2419, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_66 :
    b6r1_03bba_odBoxOk 3
      ⟨2419, 2423, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_67 :
    b6r1_03bba_odBoxOk 3
      ⟨2423, 2427, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_68 :
    b6r1_03bba_odBoxOk 3
      ⟨2427, 2431, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_69 :
    b6r1_03bba_odBoxOk 3
      ⟨2431, 2435, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_70 :
    b6r1_03bba_odBoxOk 3
      ⟨2435, 2439, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_71 :
    b6r1_03bba_odBoxOk 3
      ⟨2439, 2443, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_72 :
    b6r1_03bba_odBoxOk 3
      ⟨2443, 2451, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_73 :
    b6r1_03bba_odBoxOk 3
      ⟨2451, 2459, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_74 :
    b6r1_03bba_odBoxOk 3
      ⟨2459, 2467, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_75 :
    b6r1_03bba_odBoxOk 3
      ⟨2467, 2475, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_76 :
    b6r1_03bba_odBoxOk 3
      ⟨2475, 2483, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_77 :
    b6r1_03bba_odBoxOk 3
      ⟨2483, 2491, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_78 :
    b6r1_03bba_odBoxOk 3
      ⟨2491, 2499, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_79 :
    b6r1_03bba_odBoxOk 3
      ⟨2499, 2507, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_80 :
    b6r1_03bba_odBoxOk 3
      ⟨2507, 2515, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_81 :
    b6r1_03bba_odBoxOk 3
      ⟨2515, 2523, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_82 :
    b6r1_03bba_odBoxOk 3
      ⟨2523, 2531, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_83 :
    b6r1_03bba_odBoxOk 3
      ⟨2531, 2539, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_84 :
    b6r1_03bba_odBoxOk 3
      ⟨2539, 2547, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_85 :
    b6r1_03bba_odBoxOk 3
      ⟨2547, 2555, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_86 :
    b6r1_03bba_odBoxOk 3
      ⟨2555, 2563, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_87 :
    b6r1_03bba_odBoxOk 3
      ⟨2563, 2579, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_88 :
    b6r1_03bba_odBoxOk 3
      ⟨2579, 2595, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_89 :
    b6r1_03bba_odBoxOk 3
      ⟨2595, 2611, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_90 :
    b6r1_03bba_odBoxOk 3
      ⟨2611, 2627, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_91 :
    b6r1_03bba_odBoxOk 3
      ⟨2627, 2643, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_92 :
    b6r1_03bba_odBoxOk 3
      ⟨2643, 2659, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_93 :
    b6r1_03bba_odBoxOk 3
      ⟨2659, 2675, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_94 :
    b6r1_03bba_odBoxOk 3
      ⟨2675, 2691, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_95 :
    b6r1_03bba_odBoxOk 3
      ⟨2691, 2707, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_96 :
    b6r1_03bba_odBoxOk 3
      ⟨2707, 2723, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_97 :
    b6r1_03bba_odBoxOk 3
      ⟨2723, 2739, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_98 :
    b6r1_03bba_odBoxOk 3
      ⟨2739, 2755, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_99 :
    b6r1_03bba_odBoxOk 3
      ⟨2755, 2771, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_100 :
    b6r1_03bba_odBoxOk 3
      ⟨2771, 2787, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_101 :
    b6r1_03bba_odBoxOk 3
      ⟨2787, 2803, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_102 :
    b6r1_03bba_odBoxOk 3
      ⟨2803, 2819, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_103 :
    b6r1_03bba_odBoxOk 3
      ⟨2819, 2835, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_104 :
    b6r1_03bba_odBoxOk 3
      ⟨2835, 2851, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_105 :
    b6r1_03bba_odBoxOk 3
      ⟨2851, 2867, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_106 :
    b6r1_03bba_odBoxOk 3
      ⟨2867, 2883, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_107 :
    b6r1_03bba_odBoxOk 3
      ⟨2883, 2899, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_108 :
    b6r1_03bba_odBoxOk 3
      ⟨2899, 2915, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_109 :
    b6r1_03bba_odBoxOk 3
      ⟨2915, 2931, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_110 :
    b6r1_03bba_odBoxOk 3
      ⟨2931, 2947, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_111 :
    b6r1_03bba_odBoxOk 3
      ⟨2947, 2963, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_112 :
    b6r1_03bba_odBoxOk 3
      ⟨2963, 2979, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_113 :
    b6r1_03bba_odBoxOk 3
      ⟨2979, 2995, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_114 :
    b6r1_03bba_odBoxOk 3
      ⟨2995, 3011, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_115 :
    b6r1_03bba_odBoxOk 3
      ⟨3011, 3027, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_116 :
    b6r1_03bba_odBoxOk 3
      ⟨3027, 3043, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_117 :
    b6r1_03bba_odBoxOk 3
      ⟨3043, 3059, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_118 :
    b6r1_03bba_odBoxOk 3
      ⟨3059, 3075, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_119 :
    b6r1_03bba_odBoxOk 3
      ⟨3075, 3091, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_120 :
    b6r1_03bba_odBoxOk 3
      ⟨3091, 3107, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_121 :
    b6r1_03bba_odBoxOk 3
      ⟨3107, 3123, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_122 :
    b6r1_03bba_odBoxOk 3
      ⟨3123, 3139, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_123 :
    b6r1_03bba_odBoxOk 3
      ⟨3139, 3155, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_124 :
    b6r1_03bba_odBoxOk 3
      ⟨3155, 3171, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_125 :
    b6r1_03bba_odBoxOk 3
      ⟨3171, 3187, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_126 :
    b6r1_03bba_odBoxOk 3
      ⟨3187, 3203, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_127 :
    b6r1_03bba_odBoxOk 3
      ⟨3203, 3219, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_128 :
    b6r1_03bba_odBoxOk 3
      ⟨3219, 3235, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_129 :
    b6r1_03bba_odBoxOk 3
      ⟨3235, 3251, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_130 :
    b6r1_03bba_odBoxOk 3
      ⟨3251, 3267, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_131 :
    b6r1_03bba_odBoxOk 3
      ⟨3267, 3283, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_132 :
    b6r1_03bba_odBoxOk 3
      ⟨3283, 3299, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_133 :
    b6r1_03bba_odBoxOk 3
      ⟨3299, 3315, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_134 :
    b6r1_03bba_odBoxOk 3
      ⟨3315, 3323, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_135 :
    b6r1_03bba_odBoxOk 3
      ⟨3323, 3331, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_136 :
    b6r1_03bba_odBoxOk 3
      ⟨3331, 3339, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_137 :
    b6r1_03bba_odBoxOk 3
      ⟨3339, 3347, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_138 :
    b6r1_03bba_odBoxOk 3
      ⟨3347, 3355, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_139 :
    b6r1_03bba_odBoxOk 3
      ⟨3355, 3363, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_140 :
    b6r1_03bba_odBoxOk 3
      ⟨3363, 3371, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_141 :
    b6r1_03bba_odBoxOk 3
      ⟨3371, 3379, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_142 :
    b6r1_03bba_odBoxOk 3
      ⟨3379, 3387, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_143 :
    b6r1_03bba_odBoxOk 3
      ⟨3387, 3395, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_144 :
    b6r1_03bba_odBoxOk 3
      ⟨3395, 3403, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_145 :
    b6r1_03bba_odBoxOk 3
      ⟨3403, 3411, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_146 :
    b6r1_03bba_odBoxOk 3
      ⟨3411, 3419, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_147 :
    b6r1_03bba_odBoxOk 3
      ⟨3419, 3427, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_148 :
    b6r1_03bba_odBoxOk 3
      ⟨3427, 3435, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_149 :
    b6r1_03bba_odBoxOk 3
      ⟨3435, 3443, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_150 :
    b6r1_03bba_odBoxOk 3
      ⟨3443, 3451, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_151 :
    b6r1_03bba_odBoxOk 3
      ⟨3451, 3459, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_152 :
    b6r1_03bba_odBoxOk 3
      ⟨3459, 3467, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_153 :
    b6r1_03bba_odBoxOk 3
      ⟨3467, 3475, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_154 :
    b6r1_03bba_odBoxOk 3
      ⟨3475, 3483, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_155 :
    b6r1_03bba_odBoxOk 3
      ⟨3483, 3491, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_156 :
    b6r1_03bba_odBoxOk 3
      ⟨3491, 3499, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_157 :
    b6r1_03bba_odBoxOk 3
      ⟨3499, 3507, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_158 :
    b6r1_03bba_odBoxOk 3
      ⟨3507, 3515, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_159 :
    b6r1_03bba_odBoxOk 3
      ⟨3515, 3523, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_160 :
    b6r1_03bba_odBoxOk 3
      ⟨3523, 3531, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_161 :
    b6r1_03bba_odBoxOk 3
      ⟨3531, 3539, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_162 :
    b6r1_03bba_odBoxOk 3
      ⟨3539, 3547, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_163 :
    b6r1_03bba_odBoxOk 3
      ⟨3547, 3555, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_164 :
    b6r1_03bba_odBoxOk 3
      ⟨3555, 3559, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_165 :
    b6r1_03bba_odBoxOk 3
      ⟨3559, 3563, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_166 :
    b6r1_03bba_odBoxOk 3
      ⟨3563, 3567, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_167 :
    b6r1_03bba_odBoxOk 3
      ⟨3567, 3571, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_168 :
    b6r1_03bba_odBoxOk 3
      ⟨3571, 3575, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_169 :
    b6r1_03bba_odBoxOk 3
      ⟨3575, 3579, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_170 :
    b6r1_03bba_odBoxOk 3
      ⟨3579, 3583, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_171 :
    b6r1_03bba_odBoxOk 3
      ⟨3583, 3587, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_172 :
    b6r1_03bba_odBoxOk 3
      ⟨3587, 3591, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_173 :
    b6r1_03bba_odBoxOk 3
      ⟨3591, 3595, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_174 :
    b6r1_03bba_odBoxOk 3
      ⟨3595, 3599, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_175 :
    b6r1_03bba_odBoxOk 3
      ⟨3599, 3603, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_176 :
    b6r1_03bba_odBoxOk 3
      ⟨3603, 3607, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_177 :
    b6r1_03bba_odBoxOk 3
      ⟨3607, 3611, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_178 :
    b6r1_03bba_odBoxOk 3
      ⟨3611, 3615, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_179 :
    b6r1_03bba_odBoxOk 3
      ⟨3615, 3619, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_180 :
    b6r1_03bba_odBoxOk 3
      ⟨3619, 3623, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_181 :
    b6r1_03bba_odBoxOk 3
      ⟨3623, 3627, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_182 :
    b6r1_03bba_odBoxOk 3
      ⟨3627, 3631, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_183 :
    b6r1_03bba_odBoxOk 3
      ⟨3631, 3635, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_184 :
    b6r1_03bba_odBoxOk 3
      ⟨3635, 3639, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_185 :
    b6r1_03bba_odBoxOk 3
      ⟨3639, 3643, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_186 :
    b6r1_03bba_odBoxOk 3
      ⟨3643, 3647, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_187 :
    b6r1_03bba_odBoxOk 3
      ⟨3647, 3651, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_188 :
    b6r1_03bba_odBoxOk 3
      ⟨3651, 3655, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_189 :
    b6r1_03bba_odBoxOk 3
      ⟨3655, 3659, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_190 :
    b6r1_03bba_odBoxOk 3
      ⟨3659, 3663, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_191 :
    b6r1_03bba_odBoxOk 3
      ⟨3663, 3667, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_192 :
    b6r1_03bba_odBoxOk 3
      ⟨3667, 3671, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_193 :
    b6r1_03bba_odBoxOk 3
      ⟨3671, 3675, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_194 :
    b6r1_03bba_odBoxOk 3
      ⟨3675, 3679, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_195 :
    b6r1_03bba_odBoxOk 3
      ⟨3679, 3683, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_196 :
    b6r1_03bba_odBoxOk 3
      ⟨3683, 3687, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_197 :
    b6r1_03bba_odBoxOk 3
      ⟨3687, 3691, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_198 :
    b6r1_03bba_odBoxOk 3
      ⟨3691, 3695, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_199 :
    b6r1_03bba_odBoxOk 3
      ⟨3695, 3699, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_200 :
    b6r1_03bba_odBoxOk 3
      ⟨3699, 3703, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_201 :
    b6r1_03bba_odBoxOk 3
      ⟨3703, 3707, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_202 :
    b6r1_03bba_odBoxOk 3
      ⟨3707, 3711, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_203 :
    b6r1_03bba_odBoxOk 3
      ⟨3711, 3715, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_204 :
    b6r1_03bba_odBoxOk 3
      ⟨3715, 3719, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_205 :
    b6r1_03bba_odBoxOk 3
      ⟨3719, 3723, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_206 :
    b6r1_03bba_odBoxOk 3
      ⟨3723, 3727, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_207 :
    b6r1_03bba_odBoxOk 3
      ⟨3727, 3731, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_208 :
    b6r1_03bba_odBoxOk 3
      ⟨3731, 3735, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_209 :
    b6r1_03bba_odBoxOk 3
      ⟨3735, 3739, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_210 :
    b6r1_03bba_odBoxOk 3
      ⟨3739, 3747, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_211 :
    b6r1_03bba_odBoxOk 3
      ⟨3747, 3755, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_212 :
    b6r1_03bba_odBoxOk 3
      ⟨3755, 3763, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_213 :
    b6r1_03bba_odBoxOk 3
      ⟨3763, 3771, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_214 :
    b6r1_03bba_odBoxOk 3
      ⟨3771, 3779, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_215 :
    b6r1_03bba_odBoxOk 3
      ⟨3779, 3787, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_216 :
    b6r1_03bba_odBoxOk 3
      ⟨3787, 3795, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_217 :
    b6r1_03bba_odBoxOk 3
      ⟨3795, 3803, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_218 :
    b6r1_03bba_odBoxOk 3
      ⟨3803, 3811, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_219 :
    b6r1_03bba_odBoxOk 3
      ⟨3811, 3819, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_220 :
    b6r1_03bba_odBoxOk 3
      ⟨3819, 3827, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_221 :
    b6r1_03bba_odBoxOk 3
      ⟨3827, 3835, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_222 :
    b6r1_03bba_odBoxOk 3
      ⟨3835, 3843, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_223 :
    b6r1_03bba_odBoxOk 3
      ⟨3843, 3851, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_224 :
    b6r1_03bba_odBoxOk 3
      ⟨3851, 3859, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_225 :
    b6r1_03bba_odBoxOk 3
      ⟨3859, 3867, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_226 :
    b6r1_03bba_odBoxOk 3
      ⟨3867, 3875, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_227 :
    b6r1_03bba_odBoxOk 3
      ⟨3875, 3883, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_228 :
    b6r1_03bba_odBoxOk 3
      ⟨3883, 3891, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_229 :
    b6r1_03bba_odBoxOk 3
      ⟨3891, 3899, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_230 :
    b6r1_03bba_odBoxOk 3
      ⟨3899, 3907, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_231 :
    b6r1_03bba_odBoxOk 3
      ⟨3907, 3915, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_232 :
    b6r1_03bba_odBoxOk 3
      ⟨3915, 3923, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_233 :
    b6r1_03bba_odBoxOk 3
      ⟨3923, 3931, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_234 :
    b6r1_03bba_odBoxOk 3
      ⟨3931, 3939, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_235 :
    b6r1_03bba_odBoxOk 3
      ⟨3939, 3947, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_236 :
    b6r1_03bba_odBoxOk 3
      ⟨3947, 3963, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_237 :
    b6r1_03bba_odBoxOk 3
      ⟨3963, 3979, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_238 :
    b6r1_03bba_odBoxOk 3
      ⟨3979, 3995, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_239 :
    b6r1_03bba_odBoxOk 3
      ⟨3995, 4011, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_240 :
    b6r1_03bba_odBoxOk 3
      ⟨4011, 4027, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_241 :
    b6r1_03bba_odBoxOk 3
      ⟨4027, 4043, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_242 :
    b6r1_03bba_odBoxOk 3
      ⟨4043, 4059, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_243 :
    b6r1_03bba_odBoxOk 3
      ⟨4059, 4075, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_244 :
    b6r1_03bba_odBoxOk 3
      ⟨4075, 4091, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_245 :
    b6r1_03bba_odBoxOk 3
      ⟨4091, 4107, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_246 :
    b6r1_03bba_odBoxOk 3
      ⟨4107, 4123, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_247 :
    b6r1_03bba_odBoxOk 3
      ⟨4123, 4139, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_248 :
    b6r1_03bba_odBoxOk 3
      ⟨4139, 4155, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_249 :
    b6r1_03bba_odBoxOk 3
      ⟨4155, 4171, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_250 :
    b6r1_03bba_odBoxOk 3
      ⟨4171, 4187, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_251 :
    b6r1_03bba_odBoxOk 3
      ⟨4187, 4203, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_252 :
    b6r1_03bba_odBoxOk 3
      ⟨4203, 4219, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_253 :
    b6r1_03bba_odBoxOk 3
      ⟨4219, 4235, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_254 :
    b6r1_03bba_odBoxOk 3
      ⟨4235, 4251, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_255 :
    b6r1_03bba_odBoxOk 3
      ⟨4251, 4267, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_256 :
    b6r1_03bba_odBoxOk 3
      ⟨4267, 4283, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_257 :
    b6r1_03bba_odBoxOk 3
      ⟨4283, 4299, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_258 :
    b6r1_03bba_odBoxOk 3
      ⟨4299, 4315, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_259 :
    b6r1_03bba_odBoxOk 3
      ⟨4315, 4331, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_260 :
    b6r1_03bba_odBoxOk 3
      ⟨4331, 4347, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_261 :
    b6r1_03bba_odBoxOk 3
      ⟨4347, 4363, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_262 :
    b6r1_03bba_odBoxOk 3
      ⟨4363, 4379, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_263 :
    b6r1_03bba_odBoxOk 3
      ⟨4379, 4395, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_264 :
    b6r1_03bba_odBoxOk 3
      ⟨4395, 4427, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_265 :
    b6r1_03bba_odBoxOk 3
      ⟨4427, 4459, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_266 :
    b6r1_03bba_odBoxOk 3
      ⟨4459, 4491, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_267 :
    b6r1_03bba_odBoxOk 3
      ⟨4491, 4523, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_268 :
    b6r1_03bba_odBoxOk 3
      ⟨4523, 4555, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_269 :
    b6r1_03bba_odBoxOk 3
      ⟨4555, 4587, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_270 :
    b6r1_03bba_odBoxOk 3
      ⟨4587, 4619, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_271 :
    b6r1_03bba_odBoxOk 3
      ⟨4619, 4651, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_272 :
    b6r1_03bba_odBoxOk 3
      ⟨4651, 4683, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_273 :
    b6r1_03bba_odBoxOk 3
      ⟨4683, 4715, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_274 :
    b6r1_03bba_odBoxOk 3
      ⟨4715, 4747, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_275 :
    b6r1_03bba_odBoxOk 3
      ⟨4747, 4779, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_276 :
    b6r1_03bba_odBoxOk 3
      ⟨4779, 4811, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_277 :
    b6r1_03bba_odBoxOk 3
      ⟨4811, 4843, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_278 :
    b6r1_03bba_odBoxOk 3
      ⟨4843, 4875, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_279 :
    b6r1_03bba_odBoxOk 3
      ⟨4875, 4907, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_280 :
    b6r1_03bba_odBoxOk 3
      ⟨4907, 4939, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_281 :
    b6r1_03bba_odBoxOk 3
      ⟨4939, 4971, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_282 :
    b6r1_03bba_odBoxOk 3
      ⟨4971, 5003, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_283 :
    b6r1_03bba_odBoxOk 3
      ⟨5003, 5035, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_284 :
    b6r1_03bba_odBoxOk 3
      ⟨5035, 5067, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_285 :
    b6r1_03bba_odBoxOk 3
      ⟨5067, 5099, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_286 :
    b6r1_03bba_odBoxOk 3
      ⟨5099, 5131, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_287 :
    b6r1_03bba_odBoxOk 3
      ⟨5131, 5195, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_288 :
    b6r1_03bba_odBoxOk 3
      ⟨5195, 5259, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_289 :
    b6r1_03bba_odBoxOk 3
      ⟨5259, 5323, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_290 :
    b6r1_03bba_odBoxOk 3
      ⟨5323, 5387, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_291 :
    b6r1_03bba_odBoxOk 3
      ⟨5387, 5451, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_292 :
    b6r1_03bba_odBoxOk 3
      ⟨5451, 5515, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_293 :
    b6r1_03bba_odBoxOk 3
      ⟨5515, 5579, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_294 :
    b6r1_03bba_odBoxOk 3
      ⟨5579, 5643, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_295 :
    b6r1_03bba_odBoxOk 3
      ⟨5643, 5707, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_296 :
    b6r1_03bba_odBoxOk 3
      ⟨5707, 5771, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_297 :
    b6r1_03bba_odBoxOk 3
      ⟨5771, 5835, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_298 :
    b6r1_03bba_odBoxOk 3
      ⟨5835, 5899, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_299 :
    b6r1_03bba_odBoxOk 3
      ⟨5899, 5963, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_300 :
    b6r1_03bba_odBoxOk 3
      ⟨5963, 6027, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_301 :
    b6r1_03bba_odBoxOk 3
      ⟨6027, 6091, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_302 :
    b6r1_03bba_odBoxOk 3
      ⟨6091, 6155, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_303 :
    b6r1_03bba_odBoxOk 3
      ⟨6155, 6219, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_304 :
    b6r1_03bba_odBoxOk 3
      ⟨6219, 6283, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_305 :
    b6r1_03bba_odBoxOk 3
      ⟨6283, 6411, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_306 :
    b6r1_03bba_odBoxOk 3
      ⟨6411, 6539, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_307 :
    b6r1_03bba_odBoxOk 3
      ⟨6539, 6667, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_308 :
    b6r1_03bba_odBoxOk 3
      ⟨6667, 6795, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_309 :
    b6r1_03bba_odBoxOk 3
      ⟨6795, 6923, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_310 :
    b6r1_03bba_odBoxOk 3
      ⟨6923, 7051, 512, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_311 :
    b6r1_03bba_odBoxOk 3
      ⟨7051, 7179, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_312 :
    b6r1_03bba_odBoxOk 3
      ⟨7179, 7307, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_313 :
    b6r1_03bba_odBoxOk 3
      ⟨7307, 7435, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_314 :
    b6r1_03bba_odBoxOk 3
      ⟨7435, 7563, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_315 :
    b6r1_03bba_odBoxOk 3
      ⟨7563, 7691, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_316 :
    b6r1_03bba_odBoxOk 3
      ⟨7691, 7819, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_317 :
    b6r1_03bba_odBoxOk 3
      ⟨7819, 7947, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_318 :
    b6r1_03bba_odBoxOk 3
      ⟨7947, 8075, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_319 :
    b6r1_03bba_odBoxOk 3
      ⟨8075, 8203, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_320 :
    b6r1_03bba_odBoxOk 3
      ⟨8203, 8331, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_321 :
    b6r1_03bba_odBoxOk 3
      ⟨8331, 8459, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_322 :
    b6r1_03bba_odBoxOk 3
      ⟨8459, 8587, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_323 :
    b6r1_03bba_odBoxOk 3
      ⟨8587, 8843, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_324 :
    b6r1_03bba_odBoxOk 3
      ⟨8843, 9099, 512, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_325 :
    b6r1_03bba_odBoxOk 3
      ⟨9099, 9355, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_326 :
    b6r1_03bba_odBoxOk 3
      ⟨9355, 9611, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_327 :
    b6r1_03bba_odBoxOk 3
      ⟨9611, 9867, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_328 :
    b6r1_03bba_odBoxOk 3
      ⟨9867, 10123, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_329 :
    b6r1_03bba_odBoxOk 3
      ⟨10123, 10379, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_330 :
    b6r1_03bba_odBoxOk 3
      ⟨10379, 10635, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_331 :
    b6r1_03bba_odBoxOk 3
      ⟨10635, 10891, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_332 :
    b6r1_03bba_odBoxOk 3
      ⟨10891, 11147, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_333 :
    b6r1_03bba_odBoxOk 3
      ⟨11147, 11403, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_334 :
    b6r1_03bba_odBoxOk 3
      ⟨11403, 11659, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_335 :
    b6r1_03bba_odBoxOk 3
      ⟨11659, 11915, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_336 :
    b6r1_03bba_odBoxOk 3
      ⟨11915, 12171, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_337 :
    b6r1_03bba_odBoxOk 3
      ⟨12171, 12427, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_338 :
    b6r1_03bba_odBoxOk 3
      ⟨12427, 12683, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_339 :
    b6r1_03bba_odBoxOk 3
      ⟨12683, 12939, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_340 :
    b6r1_03bba_odBoxOk 3
      ⟨12939, 13195, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_341 :
    b6r1_03bba_odBoxOk 3
      ⟨13195, 13707, 512, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_342 :
    b6r1_03bba_odBoxOk 3
      ⟨13707, 14219, 512, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_343 :
    b6r1_03bba_odBoxOk 3
      ⟨14219, 14731, 512, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_344 :
    b6r1_03bba_odBoxOk 3
      ⟨14731, 15243, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_345 :
    b6r1_03bba_odBoxOk 3
      ⟨15243, 15755, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_346 :
    b6r1_03bba_odBoxOk 3
      ⟨15755, 16267, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_347 :
    b6r1_03bba_odBoxOk 3
      ⟨16267, 16779, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_348 :
    b6r1_03bba_odBoxOk 3
      ⟨16779, 17291, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_349 :
    b6r1_03bba_odBoxOk 3
      ⟨17291, 17803, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_350 :
    b6r1_03bba_odBoxOk 3
      ⟨17803, 18315, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_351 :
    b6r1_03bba_odBoxOk 3
      ⟨18315, 18827, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_352 :
    b6r1_03bba_odBoxOk 3
      ⟨18827, 19339, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_353 :
    b6r1_03bba_odBoxOk 3
      ⟨19339, 19851, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_354 :
    b6r1_03bba_odBoxOk 3
      ⟨19851, 20363, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_355 :
    b6r1_03bba_odBoxOk 3
      ⟨20363, 20875, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_356 :
    b6r1_03bba_odBoxOk 3
      ⟨20875, 21387, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_357 :
    b6r1_03bba_odBoxOk 3
      ⟨21387, 21899, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_358 :
    b6r1_03bba_odBoxOk 3
      ⟨21899, 22411, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_359 :
    b6r1_03bba_odBoxOk 3
      ⟨22411, 22923, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_360 :
    b6r1_03bba_odBoxOk 3
      ⟨22923, 23947, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_361 :
    b6r1_03bba_odBoxOk 3
      ⟨23947, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 3
      48 1
      2399 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 3
      48 1
      4 1 (b6r1_03bba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_59 <|
  hr
private theorem b6r1_03bba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 3
      48 1
      3091 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 3
      48 1
      2399 512 (b6r1_03bba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_119 <|
  hr
private theorem b6r1_03bba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 3
      48 1
      3619 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 3
      48 1
      3091 512 (b6r1_03bba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_179 <|
  hr
private theorem b6r1_03bba_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 3
      48 1
      4011 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 3
      48 1
      3619 512 (b6r1_03bba_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_239 <|
  hr
private theorem b6r1_03bba_od3_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 3
      48 1
      5963 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 3
      48 1
      4011 512 (b6r1_03bba_od3_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_299 <|
  hr
private theorem b6r1_03bba_od3_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 3
      48 1
      22923 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 3
      48 1
      5963 512 (b6r1_03bba_od3_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_359 <|
  hr
private theorem b6r1_03bba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 3
      48 1
      22923 512 b6r1_03bba_od3_boxes_c6 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_od3_361 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_03bba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 3
      48 1
      4 1 b6r1_03bba_od3_boxes = true :=
  b6r1_03bba_od3_ok_s0 <|
  b6r1_03bba_od3_ok_s1 <|
  b6r1_03bba_od3_ok_s2 <|
  b6r1_03bba_od3_ok_s3 <|
  b6r1_03bba_od3_ok_s4 <|
  b6r1_03bba_od3_ok_s5 <|
  b6r1_03bba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
