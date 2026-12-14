/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A06bCore

/-!
# Mixed Even Chunk 4 for `[0.517525,0.5177]x[1.3985,1.39875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `b6r3a_06b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_06b_ev8_0 :
    b6r3a_06b_evBoxOk 8 ⟨2304, 2305, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_1 :
    b6r3a_06b_evBoxOk 8 ⟨2305, 2306, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_2 :
    b6r3a_06b_evBoxOk 8 ⟨2306, 2307, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_3 :
    b6r3a_06b_evBoxOk 8 ⟨4614, 4615, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_4 :
    b6r3a_06b_evBoxOk 8 ⟨4615, 4616, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_5 :
    b6r3a_06b_evBoxOk 8 ⟨4616, 4617, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_6 :
    b6r3a_06b_evBoxOk 8 ⟨4617, 4618, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_7 :
    b6r3a_06b_evBoxOk 8 ⟨4618, 4619, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_8 :
    b6r3a_06b_evBoxOk 8 ⟨4619, 4620, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_9 :
    b6r3a_06b_evBoxOk 8 ⟨4620, 4621, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_10 :
    b6r3a_06b_evBoxOk 8 ⟨4621, 4622, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_11 :
    b6r3a_06b_evBoxOk 8 ⟨2311, 2312, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_12 :
    b6r3a_06b_evBoxOk 8 ⟨2312, 2313, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_13 :
    b6r3a_06b_evBoxOk 8 ⟨2313, 2314, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_14 :
    b6r3a_06b_evBoxOk 8 ⟨2314, 2315, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_15 :
    b6r3a_06b_evBoxOk 8 ⟨2315, 2317, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_16 :
    b6r3a_06b_evBoxOk 8 ⟨2317, 2319, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_17 :
    b6r3a_06b_evBoxOk 8 ⟨2319, 2321, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_18 :
    b6r3a_06b_evBoxOk 8 ⟨2321, 2323, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_19 :
    b6r3a_06b_evBoxOk 8 ⟨2323, 2325, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_20 :
    b6r3a_06b_evBoxOk 8 ⟨2325, 2329, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_21 :
    b6r3a_06b_evBoxOk 8 ⟨2329, 2333, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_22 :
    b6r3a_06b_evBoxOk 8 ⟨2333, 2337, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_23 :
    b6r3a_06b_evBoxOk 8 ⟨2337, 2341, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_24 :
    b6r3a_06b_evBoxOk 8 ⟨2341, 2345, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_25 :
    b6r3a_06b_evBoxOk 8 ⟨2345, 2349, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_26 :
    b6r3a_06b_evBoxOk 8 ⟨2349, 2353, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_27 :
    b6r3a_06b_evBoxOk 8 ⟨2353, 2357, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_28 :
    b6r3a_06b_evBoxOk 8 ⟨2357, 2361, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_29 :
    b6r3a_06b_evBoxOk 8 ⟨2361, 2365, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_30 :
    b6r3a_06b_evBoxOk 8 ⟨2365, 2369, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_31 :
    b6r3a_06b_evBoxOk 8 ⟨2369, 2373, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_32 :
    b6r3a_06b_evBoxOk 8 ⟨2373, 2377, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_33 :
    b6r3a_06b_evBoxOk 8 ⟨2377, 2381, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_34 :
    b6r3a_06b_evBoxOk 8 ⟨2381, 2385, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_35 :
    b6r3a_06b_evBoxOk 8 ⟨2385, 2389, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_36 :
    b6r3a_06b_evBoxOk 8 ⟨2389, 2393, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_37 :
    b6r3a_06b_evBoxOk 8 ⟨2393, 2397, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_38 :
    b6r3a_06b_evBoxOk 8 ⟨2397, 2401, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_39 :
    b6r3a_06b_evBoxOk 8 ⟨2401, 2405, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_40 :
    b6r3a_06b_evBoxOk 8 ⟨2405, 2409, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_41 :
    b6r3a_06b_evBoxOk 8 ⟨2409, 2413, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_42 :
    b6r3a_06b_evBoxOk 8 ⟨2413, 2417, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_43 :
    b6r3a_06b_evBoxOk 8 ⟨2417, 2421, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_44 :
    b6r3a_06b_evBoxOk 8 ⟨2421, 2425, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_45 :
    b6r3a_06b_evBoxOk 8 ⟨2425, 2429, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_46 :
    b6r3a_06b_evBoxOk 8 ⟨2429, 2433, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_47 :
    b6r3a_06b_evBoxOk 8 ⟨2433, 2437, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_48 :
    b6r3a_06b_evBoxOk 8 ⟨2437, 2441, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_49 :
    b6r3a_06b_evBoxOk 8 ⟨2441, 2445, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_50 :
    b6r3a_06b_evBoxOk 8 ⟨2445, 2449, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_51 :
    b6r3a_06b_evBoxOk 8 ⟨2449, 2453, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_52 :
    b6r3a_06b_evBoxOk 8 ⟨2453, 2457, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_53 :
    b6r3a_06b_evBoxOk 8 ⟨2457, 2461, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_54 :
    b6r3a_06b_evBoxOk 8 ⟨2461, 2465, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_55 :
    b6r3a_06b_evBoxOk 8 ⟨2465, 2469, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_56 :
    b6r3a_06b_evBoxOk 8 ⟨2469, 2473, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_57 :
    b6r3a_06b_evBoxOk 8 ⟨2473, 2477, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_58 :
    b6r3a_06b_evBoxOk 8 ⟨2477, 2481, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_59 :
    b6r3a_06b_evBoxOk 8 ⟨2481, 2485, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_60 :
    b6r3a_06b_evBoxOk 8 ⟨2485, 2489, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_61 :
    b6r3a_06b_evBoxOk 8 ⟨2489, 2491, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_62 :
    b6r3a_06b_evBoxOk 8 ⟨2491, 2493, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_63 :
    b6r3a_06b_evBoxOk 8 ⟨2493, 2495, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_64 :
    b6r3a_06b_evBoxOk 8 ⟨2495, 2497, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_65 :
    b6r3a_06b_evBoxOk 8 ⟨2497, 2499, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_66 :
    b6r3a_06b_evBoxOk 8 ⟨2499, 2501, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_67 :
    b6r3a_06b_evBoxOk 8 ⟨2501, 2503, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_68 :
    b6r3a_06b_evBoxOk 8 ⟨2503, 2505, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_69 :
    b6r3a_06b_evBoxOk 8 ⟨2505, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_70 :
    b6r3a_06b_evBoxOk 8 ⟨2507, 2509, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_71 :
    b6r3a_06b_evBoxOk 8 ⟨2509, 2511, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_72 :
    b6r3a_06b_evBoxOk 8 ⟨2511, 2513, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_73 :
    b6r3a_06b_evBoxOk 8 ⟨2513, 2515, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_74 :
    b6r3a_06b_evBoxOk 8 ⟨2515, 2517, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_75 :
    b6r3a_06b_evBoxOk 8 ⟨2517, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_76 :
    b6r3a_06b_evBoxOk 8 ⟨2519, 2521, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_77 :
    b6r3a_06b_evBoxOk 8 ⟨2521, 2523, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_78 :
    b6r3a_06b_evBoxOk 8 ⟨2523, 2525, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_79 :
    b6r3a_06b_evBoxOk 8 ⟨2525, 2527, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_80 :
    b6r3a_06b_evBoxOk 8 ⟨2527, 2529, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_81 :
    b6r3a_06b_evBoxOk 8 ⟨2529, 2531, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_82 :
    b6r3a_06b_evBoxOk 8 ⟨2531, 2533, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_83 :
    b6r3a_06b_evBoxOk 8 ⟨2533, 2535, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_84 :
    b6r3a_06b_evBoxOk 8 ⟨2535, 2539, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_85 :
    b6r3a_06b_evBoxOk 8 ⟨2539, 2543, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_86 :
    b6r3a_06b_evBoxOk 8 ⟨2543, 2547, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_87 :
    b6r3a_06b_evBoxOk 8 ⟨2547, 2551, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_88 :
    b6r3a_06b_evBoxOk 8 ⟨2551, 2555, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_89 :
    b6r3a_06b_evBoxOk 8 ⟨2555, 2559, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_90 :
    b6r3a_06b_evBoxOk 8 ⟨2559, 2563, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_91 :
    b6r3a_06b_evBoxOk 8 ⟨2563, 2567, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_92 :
    b6r3a_06b_evBoxOk 8 ⟨2567, 2571, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_93 :
    b6r3a_06b_evBoxOk 8 ⟨2571, 2575, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_94 :
    b6r3a_06b_evBoxOk 8 ⟨2575, 2579, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_95 :
    b6r3a_06b_evBoxOk 8 ⟨2579, 2583, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_96 :
    b6r3a_06b_evBoxOk 8 ⟨2583, 2587, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_97 :
    b6r3a_06b_evBoxOk 8 ⟨2587, 2595, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_98 :
    b6r3a_06b_evBoxOk 8 ⟨2595, 2603, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_99 :
    b6r3a_06b_evBoxOk 8 ⟨2603, 2611, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_100 :
    b6r3a_06b_evBoxOk 8 ⟨2611, 2619, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_101 :
    b6r3a_06b_evBoxOk 8 ⟨2619, 2627, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_102 :
    b6r3a_06b_evBoxOk 8 ⟨2627, 2635, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_103 :
    b6r3a_06b_evBoxOk 8 ⟨2635, 2643, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_104 :
    b6r3a_06b_evBoxOk 8 ⟨2643, 2651, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_105 :
    b6r3a_06b_evBoxOk 8 ⟨2651, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_106 :
    b6r3a_06b_evBoxOk 8 ⟨2659, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_107 :
    b6r3a_06b_evBoxOk 8 ⟨2667, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_108 :
    b6r3a_06b_evBoxOk 8 ⟨2675, 2683, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_109 :
    b6r3a_06b_evBoxOk 8 ⟨2683, 2691, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_110 :
    b6r3a_06b_evBoxOk 8 ⟨2691, 2699, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_111 :
    b6r3a_06b_evBoxOk 8 ⟨2699, 2707, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_112 :
    b6r3a_06b_evBoxOk 8 ⟨2707, 2715, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_113 :
    b6r3a_06b_evBoxOk 8 ⟨2715, 2723, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_114 :
    b6r3a_06b_evBoxOk 8 ⟨2723, 2731, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_115 :
    b6r3a_06b_evBoxOk 8 ⟨2731, 2739, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_116 :
    b6r3a_06b_evBoxOk 8 ⟨2739, 2747, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_117 :
    b6r3a_06b_evBoxOk 8 ⟨2747, 2755, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_118 :
    b6r3a_06b_evBoxOk 8 ⟨2755, 2763, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_119 :
    b6r3a_06b_evBoxOk 8 ⟨2763, 2771, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_120 :
    b6r3a_06b_evBoxOk 8 ⟨2771, 2779, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_121 :
    b6r3a_06b_evBoxOk 8 ⟨2779, 2787, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_122 :
    b6r3a_06b_evBoxOk 8 ⟨2787, 2795, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_123 :
    b6r3a_06b_evBoxOk 8 ⟨2795, 2803, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_124 :
    b6r3a_06b_evBoxOk 8 ⟨2803, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_125 :
    b6r3a_06b_evBoxOk 8 ⟨2807, 2811, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_126 :
    b6r3a_06b_evBoxOk 8 ⟨2811, 2815, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_127 :
    b6r3a_06b_evBoxOk 8 ⟨2815, 2819, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_128 :
    b6r3a_06b_evBoxOk 8 ⟨2819, 2823, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_129 :
    b6r3a_06b_evBoxOk 8 ⟨2823, 2827, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_130 :
    b6r3a_06b_evBoxOk 8 ⟨2827, 2831, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_131 :
    b6r3a_06b_evBoxOk 8 ⟨2831, 2835, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_132 :
    b6r3a_06b_evBoxOk 8 ⟨2835, 2839, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_133 :
    b6r3a_06b_evBoxOk 8 ⟨2839, 2841, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_134 :
    b6r3a_06b_evBoxOk 8 ⟨2841, 2843, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_135 :
    b6r3a_06b_evBoxOk 8 ⟨2843, 2845, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_136 :
    b6r3a_06b_evBoxOk 8 ⟨2845, 2847, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_137 :
    b6r3a_06b_evBoxOk 8 ⟨2847, 2849, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_138 :
    b6r3a_06b_evBoxOk 8 ⟨2849, 2851, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_139 :
    b6r3a_06b_evBoxOk 8 ⟨2851, 2853, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_140 :
    b6r3a_06b_evBoxOk 8 ⟨2853, 2855, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_141 :
    b6r3a_06b_evBoxOk 8 ⟨2855, 2857, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_142 :
    b6r3a_06b_evBoxOk 8 ⟨2857, 2859, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_143 :
    b6r3a_06b_evBoxOk 8 ⟨2859, 2861, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_144 :
    b6r3a_06b_evBoxOk 8 ⟨2861, 2863, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_145 :
    b6r3a_06b_evBoxOk 8 ⟨2863, 2865, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_146 :
    b6r3a_06b_evBoxOk 8 ⟨2865, 2867, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_147 :
    b6r3a_06b_evBoxOk 8 ⟨2867, 2869, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_148 :
    b6r3a_06b_evBoxOk 8 ⟨2869, 2871, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_149 :
    b6r3a_06b_evBoxOk 8 ⟨2871, 2873, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_150 :
    b6r3a_06b_evBoxOk 8 ⟨2873, 2875, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_151 :
    b6r3a_06b_evBoxOk 8 ⟨2875, 2879, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_152 :
    b6r3a_06b_evBoxOk 8 ⟨2879, 2883, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_153 :
    b6r3a_06b_evBoxOk 8 ⟨2883, 2887, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_154 :
    b6r3a_06b_evBoxOk 8 ⟨2887, 2891, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_155 :
    b6r3a_06b_evBoxOk 8 ⟨2891, 2895, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_156 :
    b6r3a_06b_evBoxOk 8 ⟨2895, 2899, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_157 :
    b6r3a_06b_evBoxOk 8 ⟨2899, 2903, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_158 :
    b6r3a_06b_evBoxOk 8 ⟨2903, 2907, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_159 :
    b6r3a_06b_evBoxOk 8 ⟨2907, 2915, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_160 :
    b6r3a_06b_evBoxOk 8 ⟨2915, 2923, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_161 :
    b6r3a_06b_evBoxOk 8 ⟨2923, 2931, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_162 :
    b6r3a_06b_evBoxOk 8 ⟨2931, 2939, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_163 :
    b6r3a_06b_evBoxOk 8 ⟨2939, 2947, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_164 :
    b6r3a_06b_evBoxOk 8 ⟨2947, 2955, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_165 :
    b6r3a_06b_evBoxOk 8 ⟨2955, 2963, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_166 :
    b6r3a_06b_evBoxOk 8 ⟨2963, 2971, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_167 :
    b6r3a_06b_evBoxOk 8 ⟨2971, 2979, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_168 :
    b6r3a_06b_evBoxOk 8 ⟨2979, 2987, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_169 :
    b6r3a_06b_evBoxOk 8 ⟨2987, 2995, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_170 :
    b6r3a_06b_evBoxOk 8 ⟨2995, 3011, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_171 :
    b6r3a_06b_evBoxOk 8 ⟨3011, 3027, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_172 :
    b6r3a_06b_evBoxOk 8 ⟨3027, 3043, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_173 :
    b6r3a_06b_evBoxOk 8 ⟨3043, 3059, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_174 :
    b6r3a_06b_evBoxOk 8 ⟨3059, 3075, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_175 :
    b6r3a_06b_evBoxOk 8 ⟨3075, 3091, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_176 :
    b6r3a_06b_evBoxOk 8 ⟨3091, 3107, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_177 :
    b6r3a_06b_evBoxOk 8 ⟨3107, 3123, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_178 :
    b6r3a_06b_evBoxOk 8 ⟨3123, 3139, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_179 :
    b6r3a_06b_evBoxOk 8 ⟨3139, 3155, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_180 :
    b6r3a_06b_evBoxOk 8 ⟨3155, 3171, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_181 :
    b6r3a_06b_evBoxOk 8 ⟨3171, 3187, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_182 :
    b6r3a_06b_evBoxOk 8 ⟨3187, 3203, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_183 :
    b6r3a_06b_evBoxOk 8 ⟨3203, 3219, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_184 :
    b6r3a_06b_evBoxOk 8 ⟨3219, 3235, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_185 :
    b6r3a_06b_evBoxOk 8 ⟨3235, 3267, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_186 :
    b6r3a_06b_evBoxOk 8 ⟨3267, 3299, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_187 :
    b6r3a_06b_evBoxOk 8 ⟨3299, 3331, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_188 :
    b6r3a_06b_evBoxOk 8 ⟨3331, 3363, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_189 :
    b6r3a_06b_evBoxOk 8 ⟨3363, 3395, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_190 :
    b6r3a_06b_evBoxOk 8 ⟨3395, 3427, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_191 :
    b6r3a_06b_evBoxOk 8 ⟨3427, 3459, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_192 :
    b6r3a_06b_evBoxOk 8 ⟨3459, 3491, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_193 :
    b6r3a_06b_evBoxOk 8 ⟨3491, 3523, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_194 :
    b6r3a_06b_evBoxOk 8 ⟨3523, 3555, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_195 :
    b6r3a_06b_evBoxOk 8 ⟨3555, 3587, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_196 :
    b6r3a_06b_evBoxOk 8 ⟨3587, 3619, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_197 :
    b6r3a_06b_evBoxOk 8 ⟨3619, 3651, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_198 :
    b6r3a_06b_evBoxOk 8 ⟨3651, 3683, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_199 :
    b6r3a_06b_evBoxOk 8 ⟨3683, 3715, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_200 :
    b6r3a_06b_evBoxOk 8 ⟨3715, 3747, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_201 :
    b6r3a_06b_evBoxOk 8 ⟨3747, 3779, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_202 :
    b6r3a_06b_evBoxOk 8 ⟨3779, 3811, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_203 :
    b6r3a_06b_evBoxOk 8 ⟨3811, 3843, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_204 :
    b6r3a_06b_evBoxOk 8 ⟨3843, 3875, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_205 :
    b6r3a_06b_evBoxOk 8 ⟨3875, 3907, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_206 :
    b6r3a_06b_evBoxOk 8 ⟨3907, 3939, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_207 :
    b6r3a_06b_evBoxOk 8 ⟨3939, 3971, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_208 :
    b6r3a_06b_evBoxOk 8 ⟨3971, 4003, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_209 :
    b6r3a_06b_evBoxOk 8 ⟨4003, 4035, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_210 :
    b6r3a_06b_evBoxOk 8 ⟨4035, 4067, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_211 :
    b6r3a_06b_evBoxOk 8 ⟨4067, 4099, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_212 :
    b6r3a_06b_evBoxOk 8 ⟨4099, 4131, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_213 :
    b6r3a_06b_evBoxOk 8 ⟨4131, 4163, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_214 :
    b6r3a_06b_evBoxOk 8 ⟨4163, 4195, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_215 :
    b6r3a_06b_evBoxOk 8 ⟨4195, 4227, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_216 :
    b6r3a_06b_evBoxOk 8 ⟨4227, 4259, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_217 :
    b6r3a_06b_evBoxOk 8 ⟨4259, 4291, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_218 :
    b6r3a_06b_evBoxOk 8 ⟨4291, 4323, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_219 :
    b6r3a_06b_evBoxOk 8 ⟨4323, 4355, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_220 :
    b6r3a_06b_evBoxOk 8 ⟨4355, 4387, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_221 :
    b6r3a_06b_evBoxOk 8 ⟨4387, 4451, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_222 :
    b6r3a_06b_evBoxOk 8 ⟨4451, 4515, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_223 :
    b6r3a_06b_evBoxOk 8 ⟨4515, 4579, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_224 :
    b6r3a_06b_evBoxOk 8 ⟨4579, 4643, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_225 :
    b6r3a_06b_evBoxOk 8 ⟨4643, 4707, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_226 :
    b6r3a_06b_evBoxOk 8 ⟨4707, 4771, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_227 :
    b6r3a_06b_evBoxOk 8 ⟨4771, 4835, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_228 :
    b6r3a_06b_evBoxOk 8 ⟨4835, 4899, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_229 :
    b6r3a_06b_evBoxOk 8 ⟨4899, 4963, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_230 :
    b6r3a_06b_evBoxOk 8 ⟨4963, 5027, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_231 :
    b6r3a_06b_evBoxOk 8 ⟨5027, 5091, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_232 :
    b6r3a_06b_evBoxOk 8 ⟨5091, 5155, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_233 :
    b6r3a_06b_evBoxOk 8 ⟨5155, 5219, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_234 :
    b6r3a_06b_evBoxOk 8 ⟨5219, 5283, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_235 :
    b6r3a_06b_evBoxOk 8 ⟨5283, 5347, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_236 :
    b6r3a_06b_evBoxOk 8 ⟨5347, 5411, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_237 :
    b6r3a_06b_evBoxOk 8 ⟨5411, 5475, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_238 :
    b6r3a_06b_evBoxOk 8 ⟨5475, 5539, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_239 :
    b6r3a_06b_evBoxOk 8 ⟨5539, 5603, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_240 :
    b6r3a_06b_evBoxOk 8 ⟨5603, 5667, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_241 :
    b6r3a_06b_evBoxOk 8 ⟨5667, 5731, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_242 :
    b6r3a_06b_evBoxOk 8 ⟨5731, 5795, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_243 :
    b6r3a_06b_evBoxOk 8 ⟨5795, 5923, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_244 :
    b6r3a_06b_evBoxOk 8 ⟨5923, 6051, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_245 :
    b6r3a_06b_evBoxOk 8 ⟨6051, 6179, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_246 :
    b6r3a_06b_evBoxOk 8 ⟨6179, 6307, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_247 :
    b6r3a_06b_evBoxOk 8 ⟨6307, 6435, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_248 :
    b6r3a_06b_evBoxOk 8 ⟨6435, 6563, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_249 :
    b6r3a_06b_evBoxOk 8 ⟨6563, 6691, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_250 :
    b6r3a_06b_evBoxOk 8 ⟨6691, 6819, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_251 :
    b6r3a_06b_evBoxOk 8 ⟨6819, 6947, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_252 :
    b6r3a_06b_evBoxOk 8 ⟨6947, 7075, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_253 :
    b6r3a_06b_evBoxOk 8 ⟨7075, 7203, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_254 :
    b6r3a_06b_evBoxOk 8 ⟨7203, 7331, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_255 :
    b6r3a_06b_evBoxOk 8 ⟨7331, 7459, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_256 :
    b6r3a_06b_evBoxOk 8 ⟨7459, 7587, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_257 :
    b6r3a_06b_evBoxOk 8 ⟨7587, 7715, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_258 :
    b6r3a_06b_evBoxOk 8 ⟨7715, 7843, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_259 :
    b6r3a_06b_evBoxOk 8 ⟨7843, 7971, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_260 :
    b6r3a_06b_evBoxOk 8 ⟨7971, 8099, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_261 :
    b6r3a_06b_evBoxOk 8 ⟨8099, 8355, 256, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_262 :
    b6r3a_06b_evBoxOk 8 ⟨8355, 8611, 256, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_263 :
    b6r3a_06b_evBoxOk 8 ⟨8611, 8867, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_264 :
    b6r3a_06b_evBoxOk 8 ⟨8867, 9123, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_265 :
    b6r3a_06b_evBoxOk 8 ⟨9123, 9379, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_266 :
    b6r3a_06b_evBoxOk 8 ⟨9379, 9635, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_267 :
    b6r3a_06b_evBoxOk 8 ⟨9635, 9891, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_268 :
    b6r3a_06b_evBoxOk 8 ⟨9891, 10147, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_269 :
    b6r3a_06b_evBoxOk 8 ⟨10147, 10403, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_270 :
    b6r3a_06b_evBoxOk 8 ⟨10403, 10659, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_271 :
    b6r3a_06b_evBoxOk 8 ⟨10659, 10915, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_272 :
    b6r3a_06b_evBoxOk 8 ⟨10915, 11171, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_273 :
    b6r3a_06b_evBoxOk 8 ⟨11171, 11427, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_274 :
    b6r3a_06b_evBoxOk 8 ⟨11427, 11683, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_275 :
    b6r3a_06b_evBoxOk 8 ⟨11683, 11939, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_276 :
    b6r3a_06b_evBoxOk 8 ⟨11939, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_m11 b6r3a_06b_m12 b6r3a_06b_m22
      b6r3a_06b_m11Col b6r3a_06b_m12Col b6r3a_06b_m22Col
      b6r3a_06b_hsI b6r3a_06b_hσI b6r3a_06b_heI
      8 48 1
      2485 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_m11 b6r3a_06b_m12 b6r3a_06b_m22
      b6r3a_06b_m11Col b6r3a_06b_m12Col b6r3a_06b_m22Col
      b6r3a_06b_hsI b6r3a_06b_hσI b6r3a_06b_heI
      8 48 1
      9 1 (b6r3a_06b_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_59 <|
  hr
private theorem b6r3a_06b_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_m11 b6r3a_06b_m12 b6r3a_06b_m22
      b6r3a_06b_m11Col b6r3a_06b_m12Col b6r3a_06b_m22Col
      b6r3a_06b_hsI b6r3a_06b_hσI b6r3a_06b_heI
      8 48 1
      2771 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_m11 b6r3a_06b_m12 b6r3a_06b_m22
      b6r3a_06b_m11Col b6r3a_06b_m12Col b6r3a_06b_m22Col
      b6r3a_06b_hsI b6r3a_06b_hσI b6r3a_06b_heI
      8 48 1
      2485 256 (b6r3a_06b_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_119 <|
  hr
private theorem b6r3a_06b_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_m11 b6r3a_06b_m12 b6r3a_06b_m22
      b6r3a_06b_m11Col b6r3a_06b_m12Col b6r3a_06b_m22Col
      b6r3a_06b_hsI b6r3a_06b_hσI b6r3a_06b_heI
      8 48 1
      3155 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_m11 b6r3a_06b_m12 b6r3a_06b_m22
      b6r3a_06b_m11Col b6r3a_06b_m12Col b6r3a_06b_m22Col
      b6r3a_06b_hsI b6r3a_06b_hσI b6r3a_06b_heI
      8 48 1
      2771 256 (b6r3a_06b_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_179 <|
  hr
private theorem b6r3a_06b_ev8_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_m11 b6r3a_06b_m12 b6r3a_06b_m22
      b6r3a_06b_m11Col b6r3a_06b_m12Col b6r3a_06b_m22Col
      b6r3a_06b_hsI b6r3a_06b_hσI b6r3a_06b_heI
      8 48 1
      5603 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_m11 b6r3a_06b_m12 b6r3a_06b_m22
      b6r3a_06b_m11Col b6r3a_06b_m12Col b6r3a_06b_m22Col
      b6r3a_06b_hsI b6r3a_06b_hσI b6r3a_06b_heI
      8 48 1
      3155 256 (b6r3a_06b_ev8_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_239 <|
  hr
private theorem b6r3a_06b_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_m11 b6r3a_06b_m12 b6r3a_06b_m22
      b6r3a_06b_m11Col b6r3a_06b_m12Col b6r3a_06b_m22Col
      b6r3a_06b_hsI b6r3a_06b_hσI b6r3a_06b_heI
      8 48 1
      5603 256 b6r3a_06b_ev8_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_ev8_276 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r3a_06b_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_m11 b6r3a_06b_m12 b6r3a_06b_m22
      b6r3a_06b_m11Col b6r3a_06b_m12Col b6r3a_06b_m22Col
      b6r3a_06b_hsI b6r3a_06b_hσI b6r3a_06b_heI
      8 48 1
      9 1 b6r3a_06b_ev8_boxes = true :=
  b6r3a_06b_ev8_ok_s0 <|
  b6r3a_06b_ev8_ok_s1 <|
  b6r3a_06b_ev8_ok_s2 <|
  b6r3a_06b_ev8_ok_s3 <|
  b6r3a_06b_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
