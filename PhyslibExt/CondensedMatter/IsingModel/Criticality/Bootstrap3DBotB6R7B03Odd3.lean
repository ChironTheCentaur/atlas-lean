/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B03Core

/-!
# Mixed Odd Chunk 3 for `[0.51805,0.5184]x[1.399915,1.39998]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r7b_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r7b_03_od3_0 :
    b6r7b_03_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_1 :
    b6r7b_03_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_2 :
    b6r7b_03_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_3 :
    b6r7b_03_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_4 :
    b6r7b_03_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_5 :
    b6r7b_03_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_6 :
    b6r7b_03_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_7 :
    b6r7b_03_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_8 :
    b6r7b_03_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_9 :
    b6r7b_03_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_10 :
    b6r7b_03_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_11 :
    b6r7b_03_odBoxOk 3
      ⟨277, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_12 :
    b6r7b_03_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_13 :
    b6r7b_03_odBoxOk 3
      ⟨281, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_14 :
    b6r7b_03_odBoxOk 3
      ⟨283, 284, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_15 :
    b6r7b_03_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_16 :
    b6r7b_03_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_17 :
    b6r7b_03_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_18 :
    b6r7b_03_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_19 :
    b6r7b_03_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_20 :
    b6r7b_03_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_21 :
    b6r7b_03_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_22 :
    b6r7b_03_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_23 :
    b6r7b_03_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_24 :
    b6r7b_03_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_25 :
    b6r7b_03_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_26 :
    b6r7b_03_odBoxOk 3
      ⟨583, 584, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_27 :
    b6r7b_03_odBoxOk 3
      ⟨584, 585, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_28 :
    b6r7b_03_odBoxOk 3
      ⟨1170, 1171, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_29 :
    b6r7b_03_odBoxOk 3
      ⟨1171, 1172, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_30 :
    b6r7b_03_odBoxOk 3
      ⟨1172, 1173, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_31 :
    b6r7b_03_odBoxOk 3
      ⟨1173, 1174, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_32 :
    b6r7b_03_odBoxOk 3
      ⟨1174, 1175, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_33 :
    b6r7b_03_odBoxOk 3
      ⟨1175, 1176, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_34 :
    b6r7b_03_odBoxOk 3
      ⟨1176, 1177, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_35 :
    b6r7b_03_odBoxOk 3
      ⟨1177, 1178, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_36 :
    b6r7b_03_odBoxOk 3
      ⟨1178, 1179, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_37 :
    b6r7b_03_odBoxOk 3
      ⟨2358, 2359, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_38 :
    b6r7b_03_odBoxOk 3
      ⟨2359, 2360, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_39 :
    b6r7b_03_odBoxOk 3
      ⟨2360, 2361, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_40 :
    b6r7b_03_odBoxOk 3
      ⟨2361, 2362, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_41 :
    b6r7b_03_odBoxOk 3
      ⟨2362, 2363, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_42 :
    b6r7b_03_odBoxOk 3
      ⟨2363, 2364, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_43 :
    b6r7b_03_odBoxOk 3
      ⟨2364, 2365, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_44 :
    b6r7b_03_odBoxOk 3
      ⟨2365, 2366, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_45 :
    b6r7b_03_odBoxOk 3
      ⟨2366, 2367, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_46 :
    b6r7b_03_odBoxOk 3
      ⟨2367, 2368, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_47 :
    b6r7b_03_odBoxOk 3
      ⟨2368, 2369, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_48 :
    b6r7b_03_odBoxOk 3
      ⟨2369, 2370, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_49 :
    b6r7b_03_odBoxOk 3
      ⟨2370, 2371, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_50 :
    b6r7b_03_odBoxOk 3
      ⟨2371, 2372, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_51 :
    b6r7b_03_odBoxOk 3
      ⟨2372, 2373, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_52 :
    b6r7b_03_odBoxOk 3
      ⟨2373, 2375, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_53 :
    b6r7b_03_odBoxOk 3
      ⟨2375, 2377, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_54 :
    b6r7b_03_odBoxOk 3
      ⟨2377, 2379, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_55 :
    b6r7b_03_odBoxOk 3
      ⟨2379, 2381, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_56 :
    b6r7b_03_odBoxOk 3
      ⟨2381, 2383, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_57 :
    b6r7b_03_odBoxOk 3
      ⟨2383, 2385, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_58 :
    b6r7b_03_odBoxOk 3
      ⟨2385, 2387, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_59 :
    b6r7b_03_odBoxOk 3
      ⟨2387, 2389, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_60 :
    b6r7b_03_odBoxOk 3
      ⟨2389, 2393, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_61 :
    b6r7b_03_odBoxOk 3
      ⟨2393, 2397, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_62 :
    b6r7b_03_odBoxOk 3
      ⟨2397, 2401, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_63 :
    b6r7b_03_odBoxOk 3
      ⟨2401, 2405, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_64 :
    b6r7b_03_odBoxOk 3
      ⟨2405, 2409, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_65 :
    b6r7b_03_odBoxOk 3
      ⟨2409, 2413, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_66 :
    b6r7b_03_odBoxOk 3
      ⟨2413, 2417, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_67 :
    b6r7b_03_odBoxOk 3
      ⟨2417, 2421, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_68 :
    b6r7b_03_odBoxOk 3
      ⟨2421, 2425, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_69 :
    b6r7b_03_odBoxOk 3
      ⟨2425, 2429, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_70 :
    b6r7b_03_odBoxOk 3
      ⟨2429, 2437, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_71 :
    b6r7b_03_odBoxOk 3
      ⟨2437, 2445, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_72 :
    b6r7b_03_odBoxOk 3
      ⟨2445, 2453, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_73 :
    b6r7b_03_odBoxOk 3
      ⟨2453, 2461, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_74 :
    b6r7b_03_odBoxOk 3
      ⟨2461, 2469, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_75 :
    b6r7b_03_odBoxOk 3
      ⟨2469, 2477, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_76 :
    b6r7b_03_odBoxOk 3
      ⟨2477, 2485, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_77 :
    b6r7b_03_odBoxOk 3
      ⟨2485, 2493, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_78 :
    b6r7b_03_odBoxOk 3
      ⟨2493, 2501, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_79 :
    b6r7b_03_odBoxOk 3
      ⟨2501, 2509, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_80 :
    b6r7b_03_odBoxOk 3
      ⟨2509, 2517, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_81 :
    b6r7b_03_odBoxOk 3
      ⟨2517, 2525, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_82 :
    b6r7b_03_odBoxOk 3
      ⟨2525, 2533, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_83 :
    b6r7b_03_odBoxOk 3
      ⟨2533, 2541, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_84 :
    b6r7b_03_odBoxOk 3
      ⟨2541, 2549, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_85 :
    b6r7b_03_odBoxOk 3
      ⟨2549, 2557, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_86 :
    b6r7b_03_odBoxOk 3
      ⟨2557, 2573, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_87 :
    b6r7b_03_odBoxOk 3
      ⟨2573, 2589, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_88 :
    b6r7b_03_odBoxOk 3
      ⟨2589, 2605, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_89 :
    b6r7b_03_odBoxOk 3
      ⟨2605, 2621, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_90 :
    b6r7b_03_odBoxOk 3
      ⟨2621, 2637, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_91 :
    b6r7b_03_odBoxOk 3
      ⟨2637, 2653, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_92 :
    b6r7b_03_odBoxOk 3
      ⟨2653, 2669, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_93 :
    b6r7b_03_odBoxOk 3
      ⟨2669, 2685, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_94 :
    b6r7b_03_odBoxOk 3
      ⟨2685, 2701, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_95 :
    b6r7b_03_odBoxOk 3
      ⟨2701, 2717, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_96 :
    b6r7b_03_odBoxOk 3
      ⟨2717, 2733, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_97 :
    b6r7b_03_odBoxOk 3
      ⟨2733, 2749, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_98 :
    b6r7b_03_odBoxOk 3
      ⟨2749, 2765, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_99 :
    b6r7b_03_odBoxOk 3
      ⟨2765, 2781, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_100 :
    b6r7b_03_odBoxOk 3
      ⟨2781, 2797, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_101 :
    b6r7b_03_odBoxOk 3
      ⟨2797, 2813, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_102 :
    b6r7b_03_odBoxOk 3
      ⟨2813, 2829, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_103 :
    b6r7b_03_odBoxOk 3
      ⟨2829, 2845, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_104 :
    b6r7b_03_odBoxOk 3
      ⟨2845, 2861, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_105 :
    b6r7b_03_odBoxOk 3
      ⟨2861, 2877, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_106 :
    b6r7b_03_odBoxOk 3
      ⟨2877, 2893, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_107 :
    b6r7b_03_odBoxOk 3
      ⟨2893, 2909, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_108 :
    b6r7b_03_odBoxOk 3
      ⟨2909, 2925, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_109 :
    b6r7b_03_odBoxOk 3
      ⟨2925, 2941, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_110 :
    b6r7b_03_odBoxOk 3
      ⟨2941, 2957, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_111 :
    b6r7b_03_odBoxOk 3
      ⟨2957, 2973, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_112 :
    b6r7b_03_odBoxOk 3
      ⟨2973, 2989, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_113 :
    b6r7b_03_odBoxOk 3
      ⟨2989, 3005, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_114 :
    b6r7b_03_odBoxOk 3
      ⟨3005, 3021, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_115 :
    b6r7b_03_odBoxOk 3
      ⟨3021, 3037, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_116 :
    b6r7b_03_odBoxOk 3
      ⟨3037, 3053, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_117 :
    b6r7b_03_odBoxOk 3
      ⟨3053, 3069, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_118 :
    b6r7b_03_odBoxOk 3
      ⟨3069, 3085, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_119 :
    b6r7b_03_odBoxOk 3
      ⟨3085, 3101, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_120 :
    b6r7b_03_odBoxOk 3
      ⟨3101, 3117, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_121 :
    b6r7b_03_odBoxOk 3
      ⟨3117, 3133, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_122 :
    b6r7b_03_odBoxOk 3
      ⟨3133, 3149, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_123 :
    b6r7b_03_odBoxOk 3
      ⟨3149, 3165, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_124 :
    b6r7b_03_odBoxOk 3
      ⟨3165, 3181, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_125 :
    b6r7b_03_odBoxOk 3
      ⟨3181, 3213, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_126 :
    b6r7b_03_odBoxOk 3
      ⟨3213, 3245, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_127 :
    b6r7b_03_odBoxOk 3
      ⟨3245, 3277, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_128 :
    b6r7b_03_odBoxOk 3
      ⟨3277, 3309, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_129 :
    b6r7b_03_odBoxOk 3
      ⟨3309, 3341, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_130 :
    b6r7b_03_odBoxOk 3
      ⟨3341, 3373, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_131 :
    b6r7b_03_odBoxOk 3
      ⟨3373, 3405, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_132 :
    b6r7b_03_odBoxOk 3
      ⟨3405, 3437, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_133 :
    b6r7b_03_odBoxOk 3
      ⟨3437, 3469, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_134 :
    b6r7b_03_odBoxOk 3
      ⟨3469, 3501, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_135 :
    b6r7b_03_odBoxOk 3
      ⟨3501, 3533, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_136 :
    b6r7b_03_odBoxOk 3
      ⟨3533, 3565, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_137 :
    b6r7b_03_odBoxOk 3
      ⟨3565, 3597, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_138 :
    b6r7b_03_odBoxOk 3
      ⟨3597, 3661, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_139 :
    b6r7b_03_odBoxOk 3
      ⟨3661, 3725, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_140 :
    b6r7b_03_odBoxOk 3
      ⟨3725, 3789, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_141 :
    b6r7b_03_odBoxOk 3
      ⟨3789, 3853, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_142 :
    b6r7b_03_odBoxOk 3
      ⟨3853, 3917, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_143 :
    b6r7b_03_odBoxOk 3
      ⟨3917, 3981, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_144 :
    b6r7b_03_odBoxOk 3
      ⟨3981, 4045, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_145 :
    b6r7b_03_odBoxOk 3
      ⟨4045, 4109, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_146 :
    b6r7b_03_odBoxOk 3
      ⟨4109, 4173, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_147 :
    b6r7b_03_odBoxOk 3
      ⟨4173, 4237, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_148 :
    b6r7b_03_odBoxOk 3
      ⟨4237, 4301, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_149 :
    b6r7b_03_odBoxOk 3
      ⟨4301, 4365, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_150 :
    b6r7b_03_odBoxOk 3
      ⟨4365, 4429, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_151 :
    b6r7b_03_odBoxOk 3
      ⟨4429, 4493, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_152 :
    b6r7b_03_odBoxOk 3
      ⟨4493, 4557, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_153 :
    b6r7b_03_odBoxOk 3
      ⟨4557, 4621, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_154 :
    b6r7b_03_odBoxOk 3
      ⟨4621, 4685, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_155 :
    b6r7b_03_odBoxOk 3
      ⟨4685, 4813, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_156 :
    b6r7b_03_odBoxOk 3
      ⟨4813, 4941, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_157 :
    b6r7b_03_odBoxOk 3
      ⟨4941, 5069, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_158 :
    b6r7b_03_odBoxOk 3
      ⟨5069, 5197, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_159 :
    b6r7b_03_odBoxOk 3
      ⟨5197, 5325, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_160 :
    b6r7b_03_odBoxOk 3
      ⟨5325, 5453, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_161 :
    b6r7b_03_odBoxOk 3
      ⟨5453, 5581, 512, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_162 :
    b6r7b_03_odBoxOk 3
      ⟨5581, 5709, 512, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_163 :
    b6r7b_03_odBoxOk 3
      ⟨5709, 5837, 512, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_164 :
    b6r7b_03_odBoxOk 3
      ⟨5837, 5965, 512, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_165 :
    b6r7b_03_odBoxOk 3
      ⟨5965, 6093, 512, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_166 :
    b6r7b_03_odBoxOk 3
      ⟨6093, 6221, 512, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_167 :
    b6r7b_03_odBoxOk 3
      ⟨6221, 6349, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_168 :
    b6r7b_03_odBoxOk 3
      ⟨6349, 6477, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_169 :
    b6r7b_03_odBoxOk 3
      ⟨6477, 6605, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_170 :
    b6r7b_03_odBoxOk 3
      ⟨6605, 6733, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_171 :
    b6r7b_03_odBoxOk 3
      ⟨6733, 6861, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_172 :
    b6r7b_03_odBoxOk 3
      ⟨6861, 6989, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_173 :
    b6r7b_03_odBoxOk 3
      ⟨6989, 7117, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_174 :
    b6r7b_03_odBoxOk 3
      ⟨7117, 7373, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_175 :
    b6r7b_03_odBoxOk 3
      ⟨7373, 7629, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_176 :
    b6r7b_03_odBoxOk 3
      ⟨7629, 7885, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_177 :
    b6r7b_03_odBoxOk 3
      ⟨7885, 8141, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_178 :
    b6r7b_03_odBoxOk 3
      ⟨8141, 8397, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_179 :
    b6r7b_03_odBoxOk 3
      ⟨8397, 8653, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_180 :
    b6r7b_03_odBoxOk 3
      ⟨8653, 8909, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_181 :
    b6r7b_03_odBoxOk 3
      ⟨8909, 9165, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_182 :
    b6r7b_03_odBoxOk 3
      ⟨9165, 9421, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_183 :
    b6r7b_03_odBoxOk 3
      ⟨9421, 9677, 512, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_184 :
    b6r7b_03_odBoxOk 3
      ⟨9677, 9933, 512, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_185 :
    b6r7b_03_odBoxOk 3
      ⟨9933, 10189, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_186 :
    b6r7b_03_odBoxOk 3
      ⟨10189, 10445, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_187 :
    b6r7b_03_odBoxOk 3
      ⟨10445, 10957, 512, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_188 :
    b6r7b_03_odBoxOk 3
      ⟨10957, 11469, 512, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_189 :
    b6r7b_03_odBoxOk 3
      ⟨11469, 11981, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_190 :
    b6r7b_03_odBoxOk 3
      ⟨11981, 12493, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_191 :
    b6r7b_03_odBoxOk 3
      ⟨12493, 13005, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_192 :
    b6r7b_03_odBoxOk 3
      ⟨13005, 13517, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_193 :
    b6r7b_03_odBoxOk 3
      ⟨13517, 14029, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_194 :
    b6r7b_03_odBoxOk 3
      ⟨14029, 14541, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_195 :
    b6r7b_03_odBoxOk 3
      ⟨14541, 15053, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_196 :
    b6r7b_03_odBoxOk 3
      ⟨15053, 15565, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_197 :
    b6r7b_03_odBoxOk 3
      ⟨15565, 16077, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_198 :
    b6r7b_03_odBoxOk 3
      ⟨16077, 17101, 512, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_199 :
    b6r7b_03_odBoxOk 3
      ⟨17101, 18125, 512, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_200 :
    b6r7b_03_odBoxOk 3
      ⟨18125, 19149, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_201 :
    b6r7b_03_odBoxOk 3
      ⟨19149, 20173, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_202 :
    b6r7b_03_odBoxOk 3
      ⟨20173, 21197, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_203 :
    b6r7b_03_odBoxOk 3
      ⟨21197, 22221, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_204 :
    b6r7b_03_odBoxOk 3
      ⟨22221, 23245, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_205 :
    b6r7b_03_odBoxOk 3
      ⟨23245, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 3
      48 1
      2389 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 3
      48 1
      4 1 (b6r7b_03_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_59 <|
  hr
private theorem b6r7b_03_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 3
      48 1
      3101 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 3
      48 1
      2389 512 (b6r7b_03_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_119 <|
  hr
private theorem b6r7b_03_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 3
      48 1
      8653 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 3
      48 1
      3101 512 (b6r7b_03_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_179 <|
  hr
private theorem b6r7b_03_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 3
      48 1
      8653 512 b6r7b_03_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od3_205 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r7b_03_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 3
      48 1
      4 1 b6r7b_03_od3_boxes = true :=
  b6r7b_03_od3_ok_s0 <|
  b6r7b_03_od3_ok_s1 <|
  b6r7b_03_od3_ok_s2 <|
  b6r7b_03_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
