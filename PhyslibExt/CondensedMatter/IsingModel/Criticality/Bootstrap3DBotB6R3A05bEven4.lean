/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A05bCore

/-!
# Mixed Even Chunk 4 for `[0.517525,0.5177]x[1.39825,1.3985]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `b6r3a_05b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_05b_ev8_0 :
    b6r3a_05b_evBoxOk 8 ⟨2304, 2305, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_1 :
    b6r3a_05b_evBoxOk 8 ⟨2305, 2306, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_2 :
    b6r3a_05b_evBoxOk 8 ⟨2306, 2307, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_3 :
    b6r3a_05b_evBoxOk 8 ⟨2307, 2308, 256, 24, 9, 2⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_4 :
    b6r3a_05b_evBoxOk 8 ⟨4616, 4617, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_5 :
    b6r3a_05b_evBoxOk 8 ⟨4617, 4618, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_6 :
    b6r3a_05b_evBoxOk 8 ⟨4618, 4619, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_7 :
    b6r3a_05b_evBoxOk 8 ⟨4619, 4620, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_8 :
    b6r3a_05b_evBoxOk 8 ⟨4620, 4621, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_9 :
    b6r3a_05b_evBoxOk 8 ⟨4621, 4622, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_10 :
    b6r3a_05b_evBoxOk 8 ⟨2311, 2312, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_11 :
    b6r3a_05b_evBoxOk 8 ⟨2312, 2313, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_12 :
    b6r3a_05b_evBoxOk 8 ⟨2313, 2314, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_13 :
    b6r3a_05b_evBoxOk 8 ⟨2314, 2315, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_14 :
    b6r3a_05b_evBoxOk 8 ⟨2315, 2317, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_15 :
    b6r3a_05b_evBoxOk 8 ⟨2317, 2319, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_16 :
    b6r3a_05b_evBoxOk 8 ⟨2319, 2321, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_17 :
    b6r3a_05b_evBoxOk 8 ⟨2321, 2323, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_18 :
    b6r3a_05b_evBoxOk 8 ⟨2323, 2325, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_19 :
    b6r3a_05b_evBoxOk 8 ⟨2325, 2329, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_20 :
    b6r3a_05b_evBoxOk 8 ⟨2329, 2333, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_21 :
    b6r3a_05b_evBoxOk 8 ⟨2333, 2337, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_22 :
    b6r3a_05b_evBoxOk 8 ⟨2337, 2341, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_23 :
    b6r3a_05b_evBoxOk 8 ⟨2341, 2345, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_24 :
    b6r3a_05b_evBoxOk 8 ⟨2345, 2349, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_25 :
    b6r3a_05b_evBoxOk 8 ⟨2349, 2353, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_26 :
    b6r3a_05b_evBoxOk 8 ⟨2353, 2357, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_27 :
    b6r3a_05b_evBoxOk 8 ⟨2357, 2361, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_28 :
    b6r3a_05b_evBoxOk 8 ⟨2361, 2365, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_29 :
    b6r3a_05b_evBoxOk 8 ⟨2365, 2369, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_30 :
    b6r3a_05b_evBoxOk 8 ⟨2369, 2373, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_31 :
    b6r3a_05b_evBoxOk 8 ⟨2373, 2377, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_32 :
    b6r3a_05b_evBoxOk 8 ⟨2377, 2381, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_33 :
    b6r3a_05b_evBoxOk 8 ⟨2381, 2385, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_34 :
    b6r3a_05b_evBoxOk 8 ⟨2385, 2389, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_35 :
    b6r3a_05b_evBoxOk 8 ⟨2389, 2393, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_36 :
    b6r3a_05b_evBoxOk 8 ⟨2393, 2397, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_37 :
    b6r3a_05b_evBoxOk 8 ⟨2397, 2401, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_38 :
    b6r3a_05b_evBoxOk 8 ⟨2401, 2405, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_39 :
    b6r3a_05b_evBoxOk 8 ⟨2405, 2409, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_40 :
    b6r3a_05b_evBoxOk 8 ⟨2409, 2413, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_41 :
    b6r3a_05b_evBoxOk 8 ⟨2413, 2417, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_42 :
    b6r3a_05b_evBoxOk 8 ⟨2417, 2421, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_43 :
    b6r3a_05b_evBoxOk 8 ⟨2421, 2425, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_44 :
    b6r3a_05b_evBoxOk 8 ⟨2425, 2429, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_45 :
    b6r3a_05b_evBoxOk 8 ⟨2429, 2433, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_46 :
    b6r3a_05b_evBoxOk 8 ⟨2433, 2437, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_47 :
    b6r3a_05b_evBoxOk 8 ⟨2437, 2441, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_48 :
    b6r3a_05b_evBoxOk 8 ⟨2441, 2445, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_49 :
    b6r3a_05b_evBoxOk 8 ⟨2445, 2449, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_50 :
    b6r3a_05b_evBoxOk 8 ⟨2449, 2453, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_51 :
    b6r3a_05b_evBoxOk 8 ⟨2453, 2457, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_52 :
    b6r3a_05b_evBoxOk 8 ⟨2457, 2461, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_53 :
    b6r3a_05b_evBoxOk 8 ⟨2461, 2465, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_54 :
    b6r3a_05b_evBoxOk 8 ⟨2465, 2469, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_55 :
    b6r3a_05b_evBoxOk 8 ⟨2469, 2473, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_56 :
    b6r3a_05b_evBoxOk 8 ⟨2473, 2477, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_57 :
    b6r3a_05b_evBoxOk 8 ⟨2477, 2481, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_58 :
    b6r3a_05b_evBoxOk 8 ⟨2481, 2485, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_59 :
    b6r3a_05b_evBoxOk 8 ⟨2485, 2489, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_60 :
    b6r3a_05b_evBoxOk 8 ⟨2489, 2491, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_61 :
    b6r3a_05b_evBoxOk 8 ⟨2491, 2493, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_62 :
    b6r3a_05b_evBoxOk 8 ⟨2493, 2495, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_63 :
    b6r3a_05b_evBoxOk 8 ⟨2495, 2497, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_64 :
    b6r3a_05b_evBoxOk 8 ⟨2497, 2499, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_65 :
    b6r3a_05b_evBoxOk 8 ⟨2499, 2501, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_66 :
    b6r3a_05b_evBoxOk 8 ⟨2501, 2503, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_67 :
    b6r3a_05b_evBoxOk 8 ⟨2503, 2505, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_68 :
    b6r3a_05b_evBoxOk 8 ⟨2505, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_69 :
    b6r3a_05b_evBoxOk 8 ⟨2507, 2509, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_70 :
    b6r3a_05b_evBoxOk 8 ⟨2509, 2511, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_71 :
    b6r3a_05b_evBoxOk 8 ⟨2511, 2513, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_72 :
    b6r3a_05b_evBoxOk 8 ⟨2513, 2515, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_73 :
    b6r3a_05b_evBoxOk 8 ⟨2515, 2517, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_74 :
    b6r3a_05b_evBoxOk 8 ⟨2517, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_75 :
    b6r3a_05b_evBoxOk 8 ⟨2519, 2521, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_76 :
    b6r3a_05b_evBoxOk 8 ⟨2521, 2523, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_77 :
    b6r3a_05b_evBoxOk 8 ⟨2523, 2525, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_78 :
    b6r3a_05b_evBoxOk 8 ⟨2525, 2527, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_79 :
    b6r3a_05b_evBoxOk 8 ⟨2527, 2529, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_80 :
    b6r3a_05b_evBoxOk 8 ⟨2529, 2531, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_81 :
    b6r3a_05b_evBoxOk 8 ⟨2531, 2533, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_82 :
    b6r3a_05b_evBoxOk 8 ⟨2533, 2535, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_83 :
    b6r3a_05b_evBoxOk 8 ⟨2535, 2539, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_84 :
    b6r3a_05b_evBoxOk 8 ⟨2539, 2543, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_85 :
    b6r3a_05b_evBoxOk 8 ⟨2543, 2547, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_86 :
    b6r3a_05b_evBoxOk 8 ⟨2547, 2551, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_87 :
    b6r3a_05b_evBoxOk 8 ⟨2551, 2555, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_88 :
    b6r3a_05b_evBoxOk 8 ⟨2555, 2559, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_89 :
    b6r3a_05b_evBoxOk 8 ⟨2559, 2563, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_90 :
    b6r3a_05b_evBoxOk 8 ⟨2563, 2567, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_91 :
    b6r3a_05b_evBoxOk 8 ⟨2567, 2571, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_92 :
    b6r3a_05b_evBoxOk 8 ⟨2571, 2575, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_93 :
    b6r3a_05b_evBoxOk 8 ⟨2575, 2579, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_94 :
    b6r3a_05b_evBoxOk 8 ⟨2579, 2583, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_95 :
    b6r3a_05b_evBoxOk 8 ⟨2583, 2587, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_96 :
    b6r3a_05b_evBoxOk 8 ⟨2587, 2595, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_97 :
    b6r3a_05b_evBoxOk 8 ⟨2595, 2603, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_98 :
    b6r3a_05b_evBoxOk 8 ⟨2603, 2611, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_99 :
    b6r3a_05b_evBoxOk 8 ⟨2611, 2619, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_100 :
    b6r3a_05b_evBoxOk 8 ⟨2619, 2627, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_101 :
    b6r3a_05b_evBoxOk 8 ⟨2627, 2635, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_102 :
    b6r3a_05b_evBoxOk 8 ⟨2635, 2643, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_103 :
    b6r3a_05b_evBoxOk 8 ⟨2643, 2651, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_104 :
    b6r3a_05b_evBoxOk 8 ⟨2651, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_105 :
    b6r3a_05b_evBoxOk 8 ⟨2659, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_106 :
    b6r3a_05b_evBoxOk 8 ⟨2667, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_107 :
    b6r3a_05b_evBoxOk 8 ⟨2675, 2683, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_108 :
    b6r3a_05b_evBoxOk 8 ⟨2683, 2691, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_109 :
    b6r3a_05b_evBoxOk 8 ⟨2691, 2699, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_110 :
    b6r3a_05b_evBoxOk 8 ⟨2699, 2707, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_111 :
    b6r3a_05b_evBoxOk 8 ⟨2707, 2715, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_112 :
    b6r3a_05b_evBoxOk 8 ⟨2715, 2723, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_113 :
    b6r3a_05b_evBoxOk 8 ⟨2723, 2731, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_114 :
    b6r3a_05b_evBoxOk 8 ⟨2731, 2739, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_115 :
    b6r3a_05b_evBoxOk 8 ⟨2739, 2747, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_116 :
    b6r3a_05b_evBoxOk 8 ⟨2747, 2755, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_117 :
    b6r3a_05b_evBoxOk 8 ⟨2755, 2763, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_118 :
    b6r3a_05b_evBoxOk 8 ⟨2763, 2771, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_119 :
    b6r3a_05b_evBoxOk 8 ⟨2771, 2779, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_120 :
    b6r3a_05b_evBoxOk 8 ⟨2779, 2787, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_121 :
    b6r3a_05b_evBoxOk 8 ⟨2787, 2795, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_122 :
    b6r3a_05b_evBoxOk 8 ⟨2795, 2803, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_123 :
    b6r3a_05b_evBoxOk 8 ⟨2803, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_124 :
    b6r3a_05b_evBoxOk 8 ⟨2807, 2811, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_125 :
    b6r3a_05b_evBoxOk 8 ⟨2811, 2815, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_126 :
    b6r3a_05b_evBoxOk 8 ⟨2815, 2819, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_127 :
    b6r3a_05b_evBoxOk 8 ⟨2819, 2823, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_128 :
    b6r3a_05b_evBoxOk 8 ⟨2823, 2827, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_129 :
    b6r3a_05b_evBoxOk 8 ⟨2827, 2831, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_130 :
    b6r3a_05b_evBoxOk 8 ⟨2831, 2835, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_131 :
    b6r3a_05b_evBoxOk 8 ⟨2835, 2839, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_132 :
    b6r3a_05b_evBoxOk 8 ⟨2839, 2843, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_133 :
    b6r3a_05b_evBoxOk 8 ⟨2843, 2845, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_134 :
    b6r3a_05b_evBoxOk 8 ⟨2845, 2847, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_135 :
    b6r3a_05b_evBoxOk 8 ⟨2847, 2849, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_136 :
    b6r3a_05b_evBoxOk 8 ⟨2849, 2851, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_137 :
    b6r3a_05b_evBoxOk 8 ⟨2851, 2853, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_138 :
    b6r3a_05b_evBoxOk 8 ⟨2853, 2855, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_139 :
    b6r3a_05b_evBoxOk 8 ⟨2855, 2857, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_140 :
    b6r3a_05b_evBoxOk 8 ⟨2857, 2859, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_141 :
    b6r3a_05b_evBoxOk 8 ⟨2859, 2861, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_142 :
    b6r3a_05b_evBoxOk 8 ⟨2861, 2863, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_143 :
    b6r3a_05b_evBoxOk 8 ⟨2863, 2865, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_144 :
    b6r3a_05b_evBoxOk 8 ⟨2865, 2867, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_145 :
    b6r3a_05b_evBoxOk 8 ⟨2867, 2869, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_146 :
    b6r3a_05b_evBoxOk 8 ⟨2869, 2871, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_147 :
    b6r3a_05b_evBoxOk 8 ⟨2871, 2873, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_148 :
    b6r3a_05b_evBoxOk 8 ⟨2873, 2877, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_149 :
    b6r3a_05b_evBoxOk 8 ⟨2877, 2881, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_150 :
    b6r3a_05b_evBoxOk 8 ⟨2881, 2885, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_151 :
    b6r3a_05b_evBoxOk 8 ⟨2885, 2889, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_152 :
    b6r3a_05b_evBoxOk 8 ⟨2889, 2893, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_153 :
    b6r3a_05b_evBoxOk 8 ⟨2893, 2897, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_154 :
    b6r3a_05b_evBoxOk 8 ⟨2897, 2901, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_155 :
    b6r3a_05b_evBoxOk 8 ⟨2901, 2905, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_156 :
    b6r3a_05b_evBoxOk 8 ⟨2905, 2909, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_157 :
    b6r3a_05b_evBoxOk 8 ⟨2909, 2917, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_158 :
    b6r3a_05b_evBoxOk 8 ⟨2917, 2925, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_159 :
    b6r3a_05b_evBoxOk 8 ⟨2925, 2933, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_160 :
    b6r3a_05b_evBoxOk 8 ⟨2933, 2941, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_161 :
    b6r3a_05b_evBoxOk 8 ⟨2941, 2949, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_162 :
    b6r3a_05b_evBoxOk 8 ⟨2949, 2957, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_163 :
    b6r3a_05b_evBoxOk 8 ⟨2957, 2965, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_164 :
    b6r3a_05b_evBoxOk 8 ⟨2965, 2973, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_165 :
    b6r3a_05b_evBoxOk 8 ⟨2973, 2981, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_166 :
    b6r3a_05b_evBoxOk 8 ⟨2981, 2989, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_167 :
    b6r3a_05b_evBoxOk 8 ⟨2989, 2997, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_168 :
    b6r3a_05b_evBoxOk 8 ⟨2997, 3013, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_169 :
    b6r3a_05b_evBoxOk 8 ⟨3013, 3029, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_170 :
    b6r3a_05b_evBoxOk 8 ⟨3029, 3045, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_171 :
    b6r3a_05b_evBoxOk 8 ⟨3045, 3061, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_172 :
    b6r3a_05b_evBoxOk 8 ⟨3061, 3077, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_173 :
    b6r3a_05b_evBoxOk 8 ⟨3077, 3093, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_174 :
    b6r3a_05b_evBoxOk 8 ⟨3093, 3109, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_175 :
    b6r3a_05b_evBoxOk 8 ⟨3109, 3125, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_176 :
    b6r3a_05b_evBoxOk 8 ⟨3125, 3141, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_177 :
    b6r3a_05b_evBoxOk 8 ⟨3141, 3157, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_178 :
    b6r3a_05b_evBoxOk 8 ⟨3157, 3173, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_179 :
    b6r3a_05b_evBoxOk 8 ⟨3173, 3189, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_180 :
    b6r3a_05b_evBoxOk 8 ⟨3189, 3205, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_181 :
    b6r3a_05b_evBoxOk 8 ⟨3205, 3221, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_182 :
    b6r3a_05b_evBoxOk 8 ⟨3221, 3253, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_183 :
    b6r3a_05b_evBoxOk 8 ⟨3253, 3285, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_184 :
    b6r3a_05b_evBoxOk 8 ⟨3285, 3317, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_185 :
    b6r3a_05b_evBoxOk 8 ⟨3317, 3349, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_186 :
    b6r3a_05b_evBoxOk 8 ⟨3349, 3381, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_187 :
    b6r3a_05b_evBoxOk 8 ⟨3381, 3413, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_188 :
    b6r3a_05b_evBoxOk 8 ⟨3413, 3445, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_189 :
    b6r3a_05b_evBoxOk 8 ⟨3445, 3477, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_190 :
    b6r3a_05b_evBoxOk 8 ⟨3477, 3509, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_191 :
    b6r3a_05b_evBoxOk 8 ⟨3509, 3541, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_192 :
    b6r3a_05b_evBoxOk 8 ⟨3541, 3573, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_193 :
    b6r3a_05b_evBoxOk 8 ⟨3573, 3605, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_194 :
    b6r3a_05b_evBoxOk 8 ⟨3605, 3637, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_195 :
    b6r3a_05b_evBoxOk 8 ⟨3637, 3669, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_196 :
    b6r3a_05b_evBoxOk 8 ⟨3669, 3701, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_197 :
    b6r3a_05b_evBoxOk 8 ⟨3701, 3733, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_198 :
    b6r3a_05b_evBoxOk 8 ⟨3733, 3765, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_199 :
    b6r3a_05b_evBoxOk 8 ⟨3765, 3797, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_200 :
    b6r3a_05b_evBoxOk 8 ⟨3797, 3829, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_201 :
    b6r3a_05b_evBoxOk 8 ⟨3829, 3861, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_202 :
    b6r3a_05b_evBoxOk 8 ⟨3861, 3893, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_203 :
    b6r3a_05b_evBoxOk 8 ⟨3893, 3925, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_204 :
    b6r3a_05b_evBoxOk 8 ⟨3925, 3957, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_205 :
    b6r3a_05b_evBoxOk 8 ⟨3957, 3989, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_206 :
    b6r3a_05b_evBoxOk 8 ⟨3989, 4021, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_207 :
    b6r3a_05b_evBoxOk 8 ⟨4021, 4053, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_208 :
    b6r3a_05b_evBoxOk 8 ⟨4053, 4085, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_209 :
    b6r3a_05b_evBoxOk 8 ⟨4085, 4117, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_210 :
    b6r3a_05b_evBoxOk 8 ⟨4117, 4149, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_211 :
    b6r3a_05b_evBoxOk 8 ⟨4149, 4181, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_212 :
    b6r3a_05b_evBoxOk 8 ⟨4181, 4213, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_213 :
    b6r3a_05b_evBoxOk 8 ⟨4213, 4245, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_214 :
    b6r3a_05b_evBoxOk 8 ⟨4245, 4277, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_215 :
    b6r3a_05b_evBoxOk 8 ⟨4277, 4309, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_216 :
    b6r3a_05b_evBoxOk 8 ⟨4309, 4341, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_217 :
    b6r3a_05b_evBoxOk 8 ⟨4341, 4373, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_218 :
    b6r3a_05b_evBoxOk 8 ⟨4373, 4405, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_219 :
    b6r3a_05b_evBoxOk 8 ⟨4405, 4469, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_220 :
    b6r3a_05b_evBoxOk 8 ⟨4469, 4533, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_221 :
    b6r3a_05b_evBoxOk 8 ⟨4533, 4597, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_222 :
    b6r3a_05b_evBoxOk 8 ⟨4597, 4661, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_223 :
    b6r3a_05b_evBoxOk 8 ⟨4661, 4725, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_224 :
    b6r3a_05b_evBoxOk 8 ⟨4725, 4789, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_225 :
    b6r3a_05b_evBoxOk 8 ⟨4789, 4853, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_226 :
    b6r3a_05b_evBoxOk 8 ⟨4853, 4917, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_227 :
    b6r3a_05b_evBoxOk 8 ⟨4917, 4981, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_228 :
    b6r3a_05b_evBoxOk 8 ⟨4981, 5045, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_229 :
    b6r3a_05b_evBoxOk 8 ⟨5045, 5109, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_230 :
    b6r3a_05b_evBoxOk 8 ⟨5109, 5173, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_231 :
    b6r3a_05b_evBoxOk 8 ⟨5173, 5237, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_232 :
    b6r3a_05b_evBoxOk 8 ⟨5237, 5301, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_233 :
    b6r3a_05b_evBoxOk 8 ⟨5301, 5365, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_234 :
    b6r3a_05b_evBoxOk 8 ⟨5365, 5429, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_235 :
    b6r3a_05b_evBoxOk 8 ⟨5429, 5493, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_236 :
    b6r3a_05b_evBoxOk 8 ⟨5493, 5557, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_237 :
    b6r3a_05b_evBoxOk 8 ⟨5557, 5621, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_238 :
    b6r3a_05b_evBoxOk 8 ⟨5621, 5685, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_239 :
    b6r3a_05b_evBoxOk 8 ⟨5685, 5749, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_240 :
    b6r3a_05b_evBoxOk 8 ⟨5749, 5813, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_241 :
    b6r3a_05b_evBoxOk 8 ⟨5813, 5941, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_242 :
    b6r3a_05b_evBoxOk 8 ⟨5941, 6069, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_243 :
    b6r3a_05b_evBoxOk 8 ⟨6069, 6197, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_244 :
    b6r3a_05b_evBoxOk 8 ⟨6197, 6325, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_245 :
    b6r3a_05b_evBoxOk 8 ⟨6325, 6453, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_246 :
    b6r3a_05b_evBoxOk 8 ⟨6453, 6581, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_247 :
    b6r3a_05b_evBoxOk 8 ⟨6581, 6709, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_248 :
    b6r3a_05b_evBoxOk 8 ⟨6709, 6837, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_249 :
    b6r3a_05b_evBoxOk 8 ⟨6837, 6965, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_250 :
    b6r3a_05b_evBoxOk 8 ⟨6965, 7093, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_251 :
    b6r3a_05b_evBoxOk 8 ⟨7093, 7221, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_252 :
    b6r3a_05b_evBoxOk 8 ⟨7221, 7349, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_253 :
    b6r3a_05b_evBoxOk 8 ⟨7349, 7477, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_254 :
    b6r3a_05b_evBoxOk 8 ⟨7477, 7605, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_255 :
    b6r3a_05b_evBoxOk 8 ⟨7605, 7733, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_256 :
    b6r3a_05b_evBoxOk 8 ⟨7733, 7861, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_257 :
    b6r3a_05b_evBoxOk 8 ⟨7861, 7989, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_258 :
    b6r3a_05b_evBoxOk 8 ⟨7989, 8117, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_259 :
    b6r3a_05b_evBoxOk 8 ⟨8117, 8373, 256, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_260 :
    b6r3a_05b_evBoxOk 8 ⟨8373, 8629, 256, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_261 :
    b6r3a_05b_evBoxOk 8 ⟨8629, 8885, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_262 :
    b6r3a_05b_evBoxOk 8 ⟨8885, 9141, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_263 :
    b6r3a_05b_evBoxOk 8 ⟨9141, 9397, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_264 :
    b6r3a_05b_evBoxOk 8 ⟨9397, 9653, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_265 :
    b6r3a_05b_evBoxOk 8 ⟨9653, 9909, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_266 :
    b6r3a_05b_evBoxOk 8 ⟨9909, 10165, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_267 :
    b6r3a_05b_evBoxOk 8 ⟨10165, 10421, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_268 :
    b6r3a_05b_evBoxOk 8 ⟨10421, 10677, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_269 :
    b6r3a_05b_evBoxOk 8 ⟨10677, 10933, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_270 :
    b6r3a_05b_evBoxOk 8 ⟨10933, 11189, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_271 :
    b6r3a_05b_evBoxOk 8 ⟨11189, 11445, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_272 :
    b6r3a_05b_evBoxOk 8 ⟨11445, 11701, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_273 :
    b6r3a_05b_evBoxOk 8 ⟨11701, 11957, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_274 :
    b6r3a_05b_evBoxOk 8 ⟨11957, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      8 48 1
      2489 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      8 48 1
      9 1 (b6r3a_05b_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_59 <|
  hr
private theorem b6r3a_05b_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      8 48 1
      2779 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      8 48 1
      2489 256 (b6r3a_05b_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_119 <|
  hr
private theorem b6r3a_05b_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      8 48 1
      3189 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      8 48 1
      2779 256 (b6r3a_05b_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_179 <|
  hr
private theorem b6r3a_05b_ev8_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      8 48 1
      5749 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      8 48 1
      3189 256 (b6r3a_05b_ev8_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_239 <|
  hr
private theorem b6r3a_05b_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      8 48 1
      5749 256 b6r3a_05b_ev8_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev8_274 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r3a_05b_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      8 48 1
      9 1 b6r3a_05b_ev8_boxes = true :=
  b6r3a_05b_ev8_ok_s0 <|
  b6r3a_05b_ev8_ok_s1 <|
  b6r3a_05b_ev8_ok_s2 <|
  b6r3a_05b_ev8_ok_s3 <|
  b6r3a_05b_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
