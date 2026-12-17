/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A06bCore

/-!
# Mixed Odd Chunk 3 for `[0.517525,0.5177]x[1.3985,1.39875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r3a_06b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_06b_od3_0 :
    b6r3a_06b_odBoxOk 3
      ⟨256, 257, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_1 :
    b6r3a_06b_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_2 :
    b6r3a_06b_odBoxOk 3
      ⟨259, 261, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_3 :
    b6r3a_06b_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_4 :
    b6r3a_06b_odBoxOk 3
      ⟨263, 265, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_5 :
    b6r3a_06b_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_6 :
    b6r3a_06b_odBoxOk 3
      ⟨267, 269, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_7 :
    b6r3a_06b_odBoxOk 3
      ⟨269, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_8 :
    b6r3a_06b_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_9 :
    b6r3a_06b_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_10 :
    b6r3a_06b_odBoxOk 3
      ⟨275, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_11 :
    b6r3a_06b_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_12 :
    b6r3a_06b_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_13 :
    b6r3a_06b_odBoxOk 3
      ⟨281, 283, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_14 :
    b6r3a_06b_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_15 :
    b6r3a_06b_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_16 :
    b6r3a_06b_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_17 :
    b6r3a_06b_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_18 :
    b6r3a_06b_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_19 :
    b6r3a_06b_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_20 :
    b6r3a_06b_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_21 :
    b6r3a_06b_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_22 :
    b6r3a_06b_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_23 :
    b6r3a_06b_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_24 :
    b6r3a_06b_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_25 :
    b6r3a_06b_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_26 :
    b6r3a_06b_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_27 :
    b6r3a_06b_odBoxOk 3
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_28 :
    b6r3a_06b_odBoxOk 3
      ⟨585, 586, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_29 :
    b6r3a_06b_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_30 :
    b6r3a_06b_odBoxOk 3
      ⟨1174, 1175, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_31 :
    b6r3a_06b_odBoxOk 3
      ⟨1175, 1176, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_32 :
    b6r3a_06b_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_33 :
    b6r3a_06b_odBoxOk 3
      ⟨1177, 1178, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_34 :
    b6r3a_06b_odBoxOk 3
      ⟨1178, 1179, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_35 :
    b6r3a_06b_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_36 :
    b6r3a_06b_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_37 :
    b6r3a_06b_odBoxOk 3
      ⟨1181, 1182, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_38 :
    b6r3a_06b_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_39 :
    b6r3a_06b_odBoxOk 3
      ⟨1183, 1184, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_40 :
    b6r3a_06b_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_41 :
    b6r3a_06b_odBoxOk 3
      ⟨1185, 1186, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_42 :
    b6r3a_06b_odBoxOk 3
      ⟨2372, 2373, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_43 :
    b6r3a_06b_odBoxOk 3
      ⟨2373, 2374, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_44 :
    b6r3a_06b_odBoxOk 3
      ⟨2374, 2375, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_45 :
    b6r3a_06b_odBoxOk 3
      ⟨2375, 2376, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_46 :
    b6r3a_06b_odBoxOk 3
      ⟨2376, 2377, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_47 :
    b6r3a_06b_odBoxOk 3
      ⟨2377, 2378, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_48 :
    b6r3a_06b_odBoxOk 3
      ⟨2378, 2379, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_49 :
    b6r3a_06b_odBoxOk 3
      ⟨2379, 2380, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_50 :
    b6r3a_06b_odBoxOk 3
      ⟨2380, 2381, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_51 :
    b6r3a_06b_odBoxOk 3
      ⟨2381, 2382, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_52 :
    b6r3a_06b_odBoxOk 3
      ⟨2382, 2383, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_53 :
    b6r3a_06b_odBoxOk 3
      ⟨2383, 2384, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_54 :
    b6r3a_06b_odBoxOk 3
      ⟨2384, 2385, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_55 :
    b6r3a_06b_odBoxOk 3
      ⟨2385, 2387, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_56 :
    b6r3a_06b_odBoxOk 3
      ⟨2387, 2389, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_57 :
    b6r3a_06b_odBoxOk 3
      ⟨2389, 2391, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_58 :
    b6r3a_06b_odBoxOk 3
      ⟨2391, 2393, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_59 :
    b6r3a_06b_odBoxOk 3
      ⟨2393, 2395, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_60 :
    b6r3a_06b_odBoxOk 3
      ⟨2395, 2397, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_61 :
    b6r3a_06b_odBoxOk 3
      ⟨2397, 2399, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_62 :
    b6r3a_06b_odBoxOk 3
      ⟨2399, 2401, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_63 :
    b6r3a_06b_odBoxOk 3
      ⟨2401, 2403, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_64 :
    b6r3a_06b_odBoxOk 3
      ⟨2403, 2405, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_65 :
    b6r3a_06b_odBoxOk 3
      ⟨2405, 2409, 512, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_66 :
    b6r3a_06b_odBoxOk 3
      ⟨2409, 2413, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_67 :
    b6r3a_06b_odBoxOk 3
      ⟨2413, 2417, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_68 :
    b6r3a_06b_odBoxOk 3
      ⟨2417, 2421, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_69 :
    b6r3a_06b_odBoxOk 3
      ⟨2421, 2425, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_70 :
    b6r3a_06b_odBoxOk 3
      ⟨2425, 2429, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_71 :
    b6r3a_06b_odBoxOk 3
      ⟨2429, 2433, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_72 :
    b6r3a_06b_odBoxOk 3
      ⟨2433, 2437, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_73 :
    b6r3a_06b_odBoxOk 3
      ⟨2437, 2441, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_74 :
    b6r3a_06b_odBoxOk 3
      ⟨2441, 2445, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_75 :
    b6r3a_06b_odBoxOk 3
      ⟨2445, 2449, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_76 :
    b6r3a_06b_odBoxOk 3
      ⟨2449, 2453, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_77 :
    b6r3a_06b_odBoxOk 3
      ⟨2453, 2461, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_78 :
    b6r3a_06b_odBoxOk 3
      ⟨2461, 2469, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_79 :
    b6r3a_06b_odBoxOk 3
      ⟨2469, 2477, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_80 :
    b6r3a_06b_odBoxOk 3
      ⟨2477, 2485, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_81 :
    b6r3a_06b_odBoxOk 3
      ⟨2485, 2493, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_82 :
    b6r3a_06b_odBoxOk 3
      ⟨2493, 2501, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_83 :
    b6r3a_06b_odBoxOk 3
      ⟨2501, 2509, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_84 :
    b6r3a_06b_odBoxOk 3
      ⟨2509, 2517, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_85 :
    b6r3a_06b_odBoxOk 3
      ⟨2517, 2525, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_86 :
    b6r3a_06b_odBoxOk 3
      ⟨2525, 2533, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_87 :
    b6r3a_06b_odBoxOk 3
      ⟨2533, 2541, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_88 :
    b6r3a_06b_odBoxOk 3
      ⟨2541, 2549, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_89 :
    b6r3a_06b_odBoxOk 3
      ⟨2549, 2557, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_90 :
    b6r3a_06b_odBoxOk 3
      ⟨2557, 2565, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_91 :
    b6r3a_06b_odBoxOk 3
      ⟨2565, 2573, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_92 :
    b6r3a_06b_odBoxOk 3
      ⟨2573, 2581, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_93 :
    b6r3a_06b_odBoxOk 3
      ⟨2581, 2589, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_94 :
    b6r3a_06b_odBoxOk 3
      ⟨2589, 2597, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_95 :
    b6r3a_06b_odBoxOk 3
      ⟨2597, 2613, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_96 :
    b6r3a_06b_odBoxOk 3
      ⟨2613, 2629, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_97 :
    b6r3a_06b_odBoxOk 3
      ⟨2629, 2645, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_98 :
    b6r3a_06b_odBoxOk 3
      ⟨2645, 2661, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_99 :
    b6r3a_06b_odBoxOk 3
      ⟨2661, 2677, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_100 :
    b6r3a_06b_odBoxOk 3
      ⟨2677, 2693, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_101 :
    b6r3a_06b_odBoxOk 3
      ⟨2693, 2709, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_102 :
    b6r3a_06b_odBoxOk 3
      ⟨2709, 2725, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_103 :
    b6r3a_06b_odBoxOk 3
      ⟨2725, 2741, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_104 :
    b6r3a_06b_odBoxOk 3
      ⟨2741, 2757, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_105 :
    b6r3a_06b_odBoxOk 3
      ⟨2757, 2773, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_106 :
    b6r3a_06b_odBoxOk 3
      ⟨2773, 2789, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_107 :
    b6r3a_06b_odBoxOk 3
      ⟨2789, 2805, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_108 :
    b6r3a_06b_odBoxOk 3
      ⟨2805, 2821, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_109 :
    b6r3a_06b_odBoxOk 3
      ⟨2821, 2837, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_110 :
    b6r3a_06b_odBoxOk 3
      ⟨2837, 2853, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_111 :
    b6r3a_06b_odBoxOk 3
      ⟨2853, 2869, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_112 :
    b6r3a_06b_odBoxOk 3
      ⟨2869, 2885, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_113 :
    b6r3a_06b_odBoxOk 3
      ⟨2885, 2901, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_114 :
    b6r3a_06b_odBoxOk 3
      ⟨2901, 2917, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_115 :
    b6r3a_06b_odBoxOk 3
      ⟨2917, 2933, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_116 :
    b6r3a_06b_odBoxOk 3
      ⟨2933, 2949, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_117 :
    b6r3a_06b_odBoxOk 3
      ⟨2949, 2965, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_118 :
    b6r3a_06b_odBoxOk 3
      ⟨2965, 2981, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_119 :
    b6r3a_06b_odBoxOk 3
      ⟨2981, 2997, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_120 :
    b6r3a_06b_odBoxOk 3
      ⟨2997, 3013, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_121 :
    b6r3a_06b_odBoxOk 3
      ⟨3013, 3029, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_122 :
    b6r3a_06b_odBoxOk 3
      ⟨3029, 3045, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_123 :
    b6r3a_06b_odBoxOk 3
      ⟨3045, 3061, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_124 :
    b6r3a_06b_odBoxOk 3
      ⟨3061, 3077, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_125 :
    b6r3a_06b_odBoxOk 3
      ⟨3077, 3093, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_126 :
    b6r3a_06b_odBoxOk 3
      ⟨3093, 3109, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_127 :
    b6r3a_06b_odBoxOk 3
      ⟨3109, 3125, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_128 :
    b6r3a_06b_odBoxOk 3
      ⟨3125, 3141, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_129 :
    b6r3a_06b_odBoxOk 3
      ⟨3141, 3157, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_130 :
    b6r3a_06b_odBoxOk 3
      ⟨3157, 3173, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_131 :
    b6r3a_06b_odBoxOk 3
      ⟨3173, 3189, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_132 :
    b6r3a_06b_odBoxOk 3
      ⟨3189, 3197, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_133 :
    b6r3a_06b_odBoxOk 3
      ⟨3197, 3205, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_134 :
    b6r3a_06b_odBoxOk 3
      ⟨3205, 3213, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_135 :
    b6r3a_06b_odBoxOk 3
      ⟨3213, 3221, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_136 :
    b6r3a_06b_odBoxOk 3
      ⟨3221, 3229, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_137 :
    b6r3a_06b_odBoxOk 3
      ⟨3229, 3237, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_138 :
    b6r3a_06b_odBoxOk 3
      ⟨3237, 3245, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_139 :
    b6r3a_06b_odBoxOk 3
      ⟨3245, 3253, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_140 :
    b6r3a_06b_odBoxOk 3
      ⟨3253, 3261, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_141 :
    b6r3a_06b_odBoxOk 3
      ⟨3261, 3269, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_142 :
    b6r3a_06b_odBoxOk 3
      ⟨3269, 3277, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_143 :
    b6r3a_06b_odBoxOk 3
      ⟨3277, 3285, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_144 :
    b6r3a_06b_odBoxOk 3
      ⟨3285, 3293, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_145 :
    b6r3a_06b_odBoxOk 3
      ⟨3293, 3301, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_146 :
    b6r3a_06b_odBoxOk 3
      ⟨3301, 3309, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_147 :
    b6r3a_06b_odBoxOk 3
      ⟨3309, 3317, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_148 :
    b6r3a_06b_odBoxOk 3
      ⟨3317, 3325, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_149 :
    b6r3a_06b_odBoxOk 3
      ⟨3325, 3333, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_150 :
    b6r3a_06b_odBoxOk 3
      ⟨3333, 3341, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_151 :
    b6r3a_06b_odBoxOk 3
      ⟨3341, 3349, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_152 :
    b6r3a_06b_odBoxOk 3
      ⟨3349, 3357, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_153 :
    b6r3a_06b_odBoxOk 3
      ⟨3357, 3365, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_154 :
    b6r3a_06b_odBoxOk 3
      ⟨3365, 3373, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_155 :
    b6r3a_06b_odBoxOk 3
      ⟨3373, 3381, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_156 :
    b6r3a_06b_odBoxOk 3
      ⟨3381, 3389, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_157 :
    b6r3a_06b_odBoxOk 3
      ⟨3389, 3397, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_158 :
    b6r3a_06b_odBoxOk 3
      ⟨3397, 3405, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_159 :
    b6r3a_06b_odBoxOk 3
      ⟨3405, 3413, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_160 :
    b6r3a_06b_odBoxOk 3
      ⟨3413, 3421, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_161 :
    b6r3a_06b_odBoxOk 3
      ⟨3421, 3429, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_162 :
    b6r3a_06b_odBoxOk 3
      ⟨3429, 3437, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_163 :
    b6r3a_06b_odBoxOk 3
      ⟨3437, 3445, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_164 :
    b6r3a_06b_odBoxOk 3
      ⟨3445, 3453, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_165 :
    b6r3a_06b_odBoxOk 3
      ⟨3453, 3461, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_166 :
    b6r3a_06b_odBoxOk 3
      ⟨3461, 3469, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_167 :
    b6r3a_06b_odBoxOk 3
      ⟨3469, 3477, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_168 :
    b6r3a_06b_odBoxOk 3
      ⟨3477, 3485, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_169 :
    b6r3a_06b_odBoxOk 3
      ⟨3485, 3493, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_170 :
    b6r3a_06b_odBoxOk 3
      ⟨3493, 3501, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_171 :
    b6r3a_06b_odBoxOk 3
      ⟨3501, 3509, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_172 :
    b6r3a_06b_odBoxOk 3
      ⟨3509, 3517, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_173 :
    b6r3a_06b_odBoxOk 3
      ⟨3517, 3525, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_174 :
    b6r3a_06b_odBoxOk 3
      ⟨3525, 3533, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_175 :
    b6r3a_06b_odBoxOk 3
      ⟨3533, 3541, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_176 :
    b6r3a_06b_odBoxOk 3
      ⟨3541, 3549, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_177 :
    b6r3a_06b_odBoxOk 3
      ⟨3549, 3557, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_178 :
    b6r3a_06b_odBoxOk 3
      ⟨3557, 3565, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_179 :
    b6r3a_06b_odBoxOk 3
      ⟨3565, 3573, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_180 :
    b6r3a_06b_odBoxOk 3
      ⟨3573, 3581, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_181 :
    b6r3a_06b_odBoxOk 3
      ⟨3581, 3589, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_182 :
    b6r3a_06b_odBoxOk 3
      ⟨3589, 3597, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_183 :
    b6r3a_06b_odBoxOk 3
      ⟨3597, 3605, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_184 :
    b6r3a_06b_odBoxOk 3
      ⟨3605, 3613, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_185 :
    b6r3a_06b_odBoxOk 3
      ⟨3613, 3621, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_186 :
    b6r3a_06b_odBoxOk 3
      ⟨3621, 3629, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_187 :
    b6r3a_06b_odBoxOk 3
      ⟨3629, 3637, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_188 :
    b6r3a_06b_odBoxOk 3
      ⟨3637, 3645, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_189 :
    b6r3a_06b_odBoxOk 3
      ⟨3645, 3653, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_190 :
    b6r3a_06b_odBoxOk 3
      ⟨3653, 3661, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_191 :
    b6r3a_06b_odBoxOk 3
      ⟨3661, 3669, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_192 :
    b6r3a_06b_odBoxOk 3
      ⟨3669, 3677, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_193 :
    b6r3a_06b_odBoxOk 3
      ⟨3677, 3685, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_194 :
    b6r3a_06b_odBoxOk 3
      ⟨3685, 3693, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_195 :
    b6r3a_06b_odBoxOk 3
      ⟨3693, 3701, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_196 :
    b6r3a_06b_odBoxOk 3
      ⟨3701, 3709, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_197 :
    b6r3a_06b_odBoxOk 3
      ⟨3709, 3717, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_198 :
    b6r3a_06b_odBoxOk 3
      ⟨3717, 3725, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_199 :
    b6r3a_06b_odBoxOk 3
      ⟨3725, 3733, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_200 :
    b6r3a_06b_odBoxOk 3
      ⟨3733, 3741, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_201 :
    b6r3a_06b_odBoxOk 3
      ⟨3741, 3749, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_202 :
    b6r3a_06b_odBoxOk 3
      ⟨3749, 3757, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_203 :
    b6r3a_06b_odBoxOk 3
      ⟨3757, 3765, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_204 :
    b6r3a_06b_odBoxOk 3
      ⟨3765, 3773, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_205 :
    b6r3a_06b_odBoxOk 3
      ⟨3773, 3781, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_206 :
    b6r3a_06b_odBoxOk 3
      ⟨3781, 3789, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_207 :
    b6r3a_06b_odBoxOk 3
      ⟨3789, 3797, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_208 :
    b6r3a_06b_odBoxOk 3
      ⟨3797, 3805, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_209 :
    b6r3a_06b_odBoxOk 3
      ⟨3805, 3813, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_210 :
    b6r3a_06b_odBoxOk 3
      ⟨3813, 3821, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_211 :
    b6r3a_06b_odBoxOk 3
      ⟨3821, 3829, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_212 :
    b6r3a_06b_odBoxOk 3
      ⟨3829, 3837, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_213 :
    b6r3a_06b_odBoxOk 3
      ⟨3837, 3845, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_214 :
    b6r3a_06b_odBoxOk 3
      ⟨3845, 3853, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_215 :
    b6r3a_06b_odBoxOk 3
      ⟨3853, 3861, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_216 :
    b6r3a_06b_odBoxOk 3
      ⟨3861, 3869, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_217 :
    b6r3a_06b_odBoxOk 3
      ⟨3869, 3877, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_218 :
    b6r3a_06b_odBoxOk 3
      ⟨3877, 3885, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_219 :
    b6r3a_06b_odBoxOk 3
      ⟨3885, 3893, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_220 :
    b6r3a_06b_odBoxOk 3
      ⟨3893, 3901, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_221 :
    b6r3a_06b_odBoxOk 3
      ⟨3901, 3909, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_222 :
    b6r3a_06b_odBoxOk 3
      ⟨3909, 3917, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_223 :
    b6r3a_06b_odBoxOk 3
      ⟨3917, 3925, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_224 :
    b6r3a_06b_odBoxOk 3
      ⟨3925, 3933, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_225 :
    b6r3a_06b_odBoxOk 3
      ⟨3933, 3941, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_226 :
    b6r3a_06b_odBoxOk 3
      ⟨3941, 3949, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_227 :
    b6r3a_06b_odBoxOk 3
      ⟨3949, 3957, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_228 :
    b6r3a_06b_odBoxOk 3
      ⟨3957, 3965, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_229 :
    b6r3a_06b_odBoxOk 3
      ⟨3965, 3973, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_230 :
    b6r3a_06b_odBoxOk 3
      ⟨3973, 3981, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_231 :
    b6r3a_06b_odBoxOk 3
      ⟨3981, 3989, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_232 :
    b6r3a_06b_odBoxOk 3
      ⟨3989, 3997, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_233 :
    b6r3a_06b_odBoxOk 3
      ⟨3997, 4005, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_234 :
    b6r3a_06b_odBoxOk 3
      ⟨4005, 4013, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_235 :
    b6r3a_06b_odBoxOk 3
      ⟨4013, 4021, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_236 :
    b6r3a_06b_odBoxOk 3
      ⟨4021, 4029, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_237 :
    b6r3a_06b_odBoxOk 3
      ⟨4029, 4037, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_238 :
    b6r3a_06b_odBoxOk 3
      ⟨4037, 4045, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_239 :
    b6r3a_06b_odBoxOk 3
      ⟨4045, 4053, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_240 :
    b6r3a_06b_odBoxOk 3
      ⟨4053, 4061, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_241 :
    b6r3a_06b_odBoxOk 3
      ⟨4061, 4069, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_242 :
    b6r3a_06b_odBoxOk 3
      ⟨4069, 4077, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_243 :
    b6r3a_06b_odBoxOk 3
      ⟨4077, 4085, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_244 :
    b6r3a_06b_odBoxOk 3
      ⟨4085, 4093, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_245 :
    b6r3a_06b_odBoxOk 3
      ⟨4093, 4101, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_246 :
    b6r3a_06b_odBoxOk 3
      ⟨4101, 4109, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_247 :
    b6r3a_06b_odBoxOk 3
      ⟨4109, 4117, 512, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_248 :
    b6r3a_06b_odBoxOk 3
      ⟨4117, 4125, 512, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_249 :
    b6r3a_06b_odBoxOk 3
      ⟨4125, 4133, 512, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_250 :
    b6r3a_06b_odBoxOk 3
      ⟨4133, 4137, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_251 :
    b6r3a_06b_odBoxOk 3
      ⟨4137, 4141, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_252 :
    b6r3a_06b_odBoxOk 3
      ⟨4141, 4145, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_253 :
    b6r3a_06b_odBoxOk 3
      ⟨4145, 4149, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_254 :
    b6r3a_06b_odBoxOk 3
      ⟨4149, 4153, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_255 :
    b6r3a_06b_odBoxOk 3
      ⟨4153, 4157, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_256 :
    b6r3a_06b_odBoxOk 3
      ⟨4157, 4161, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_257 :
    b6r3a_06b_odBoxOk 3
      ⟨4161, 4165, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_258 :
    b6r3a_06b_odBoxOk 3
      ⟨4165, 4169, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_259 :
    b6r3a_06b_odBoxOk 3
      ⟨4169, 4173, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_260 :
    b6r3a_06b_odBoxOk 3
      ⟨4173, 4177, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_261 :
    b6r3a_06b_odBoxOk 3
      ⟨4177, 4181, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_262 :
    b6r3a_06b_odBoxOk 3
      ⟨4181, 4185, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_263 :
    b6r3a_06b_odBoxOk 3
      ⟨4185, 4189, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_264 :
    b6r3a_06b_odBoxOk 3
      ⟨4189, 4193, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_265 :
    b6r3a_06b_odBoxOk 3
      ⟨4193, 4197, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_266 :
    b6r3a_06b_odBoxOk 3
      ⟨4197, 4201, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_267 :
    b6r3a_06b_odBoxOk 3
      ⟨4201, 4205, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_268 :
    b6r3a_06b_odBoxOk 3
      ⟨4205, 4209, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_269 :
    b6r3a_06b_odBoxOk 3
      ⟨4209, 4213, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_270 :
    b6r3a_06b_odBoxOk 3
      ⟨4213, 4217, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_271 :
    b6r3a_06b_odBoxOk 3
      ⟨4217, 4221, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_272 :
    b6r3a_06b_odBoxOk 3
      ⟨4221, 4225, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_273 :
    b6r3a_06b_odBoxOk 3
      ⟨4225, 4229, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_274 :
    b6r3a_06b_odBoxOk 3
      ⟨4229, 4233, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_275 :
    b6r3a_06b_odBoxOk 3
      ⟨4233, 4237, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_276 :
    b6r3a_06b_odBoxOk 3
      ⟨4237, 4241, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_277 :
    b6r3a_06b_odBoxOk 3
      ⟨4241, 4245, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_278 :
    b6r3a_06b_odBoxOk 3
      ⟨4245, 4249, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_279 :
    b6r3a_06b_odBoxOk 3
      ⟨4249, 4253, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_280 :
    b6r3a_06b_odBoxOk 3
      ⟨4253, 4257, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_281 :
    b6r3a_06b_odBoxOk 3
      ⟨4257, 4261, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_282 :
    b6r3a_06b_odBoxOk 3
      ⟨4261, 4265, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_283 :
    b6r3a_06b_odBoxOk 3
      ⟨4265, 4269, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_284 :
    b6r3a_06b_odBoxOk 3
      ⟨4269, 4273, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_285 :
    b6r3a_06b_odBoxOk 3
      ⟨4273, 4277, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_286 :
    b6r3a_06b_odBoxOk 3
      ⟨4277, 4281, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_287 :
    b6r3a_06b_odBoxOk 3
      ⟨4281, 4285, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_288 :
    b6r3a_06b_odBoxOk 3
      ⟨4285, 4289, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_289 :
    b6r3a_06b_odBoxOk 3
      ⟨4289, 4293, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_290 :
    b6r3a_06b_odBoxOk 3
      ⟨4293, 4297, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_291 :
    b6r3a_06b_odBoxOk 3
      ⟨4297, 4301, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_292 :
    b6r3a_06b_odBoxOk 3
      ⟨4301, 4305, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_293 :
    b6r3a_06b_odBoxOk 3
      ⟨4305, 4309, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_294 :
    b6r3a_06b_odBoxOk 3
      ⟨4309, 4313, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_295 :
    b6r3a_06b_odBoxOk 3
      ⟨4313, 4317, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_296 :
    b6r3a_06b_odBoxOk 3
      ⟨4317, 4321, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_297 :
    b6r3a_06b_odBoxOk 3
      ⟨4321, 4325, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_298 :
    b6r3a_06b_odBoxOk 3
      ⟨4325, 4329, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_299 :
    b6r3a_06b_odBoxOk 3
      ⟨4329, 4333, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_300 :
    b6r3a_06b_odBoxOk 3
      ⟨4333, 4337, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_301 :
    b6r3a_06b_odBoxOk 3
      ⟨4337, 4341, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_302 :
    b6r3a_06b_odBoxOk 3
      ⟨4341, 4345, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_303 :
    b6r3a_06b_odBoxOk 3
      ⟨4345, 4349, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_304 :
    b6r3a_06b_odBoxOk 3
      ⟨4349, 4353, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_305 :
    b6r3a_06b_odBoxOk 3
      ⟨4353, 4357, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_306 :
    b6r3a_06b_odBoxOk 3
      ⟨4357, 4361, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_307 :
    b6r3a_06b_odBoxOk 3
      ⟨4361, 4365, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_308 :
    b6r3a_06b_odBoxOk 3
      ⟨4365, 4369, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_309 :
    b6r3a_06b_odBoxOk 3
      ⟨4369, 4377, 512, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_310 :
    b6r3a_06b_odBoxOk 3
      ⟨4377, 4385, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_311 :
    b6r3a_06b_odBoxOk 3
      ⟨4385, 4393, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_312 :
    b6r3a_06b_odBoxOk 3
      ⟨4393, 4401, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_313 :
    b6r3a_06b_odBoxOk 3
      ⟨4401, 4409, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_314 :
    b6r3a_06b_odBoxOk 3
      ⟨4409, 4417, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_315 :
    b6r3a_06b_odBoxOk 3
      ⟨4417, 4425, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_316 :
    b6r3a_06b_odBoxOk 3
      ⟨4425, 4433, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_317 :
    b6r3a_06b_odBoxOk 3
      ⟨4433, 4441, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_318 :
    b6r3a_06b_odBoxOk 3
      ⟨4441, 4449, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_319 :
    b6r3a_06b_odBoxOk 3
      ⟨4449, 4457, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_320 :
    b6r3a_06b_odBoxOk 3
      ⟨4457, 4465, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_321 :
    b6r3a_06b_odBoxOk 3
      ⟨4465, 4473, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_322 :
    b6r3a_06b_odBoxOk 3
      ⟨4473, 4481, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_323 :
    b6r3a_06b_odBoxOk 3
      ⟨4481, 4489, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_324 :
    b6r3a_06b_odBoxOk 3
      ⟨4489, 4497, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_325 :
    b6r3a_06b_odBoxOk 3
      ⟨4497, 4505, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_326 :
    b6r3a_06b_odBoxOk 3
      ⟨4505, 4513, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_327 :
    b6r3a_06b_odBoxOk 3
      ⟨4513, 4521, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_328 :
    b6r3a_06b_odBoxOk 3
      ⟨4521, 4529, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_329 :
    b6r3a_06b_odBoxOk 3
      ⟨4529, 4537, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_330 :
    b6r3a_06b_odBoxOk 3
      ⟨4537, 4545, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_331 :
    b6r3a_06b_odBoxOk 3
      ⟨4545, 4553, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_332 :
    b6r3a_06b_odBoxOk 3
      ⟨4553, 4561, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_333 :
    b6r3a_06b_odBoxOk 3
      ⟨4561, 4577, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_334 :
    b6r3a_06b_odBoxOk 3
      ⟨4577, 4593, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_335 :
    b6r3a_06b_odBoxOk 3
      ⟨4593, 4609, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_336 :
    b6r3a_06b_odBoxOk 3
      ⟨4609, 4625, 512, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_337 :
    b6r3a_06b_odBoxOk 3
      ⟨4625, 4641, 512, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_338 :
    b6r3a_06b_odBoxOk 3
      ⟨4641, 4657, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_339 :
    b6r3a_06b_odBoxOk 3
      ⟨4657, 4673, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_340 :
    b6r3a_06b_odBoxOk 3
      ⟨4673, 4689, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_341 :
    b6r3a_06b_odBoxOk 3
      ⟨4689, 4705, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_342 :
    b6r3a_06b_odBoxOk 3
      ⟨4705, 4721, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_343 :
    b6r3a_06b_odBoxOk 3
      ⟨4721, 4737, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_344 :
    b6r3a_06b_odBoxOk 3
      ⟨4737, 4753, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_345 :
    b6r3a_06b_odBoxOk 3
      ⟨4753, 4769, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_346 :
    b6r3a_06b_odBoxOk 3
      ⟨4769, 4785, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_347 :
    b6r3a_06b_odBoxOk 3
      ⟨4785, 4801, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_348 :
    b6r3a_06b_odBoxOk 3
      ⟨4801, 4817, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_349 :
    b6r3a_06b_odBoxOk 3
      ⟨4817, 4833, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_350 :
    b6r3a_06b_odBoxOk 3
      ⟨4833, 4849, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_351 :
    b6r3a_06b_odBoxOk 3
      ⟨4849, 4865, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_352 :
    b6r3a_06b_odBoxOk 3
      ⟨4865, 4881, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_353 :
    b6r3a_06b_odBoxOk 3
      ⟨4881, 4897, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_354 :
    b6r3a_06b_odBoxOk 3
      ⟨4897, 4929, 512, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_355 :
    b6r3a_06b_odBoxOk 3
      ⟨4929, 4961, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_356 :
    b6r3a_06b_odBoxOk 3
      ⟨4961, 4993, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_357 :
    b6r3a_06b_odBoxOk 3
      ⟨4993, 5025, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_358 :
    b6r3a_06b_odBoxOk 3
      ⟨5025, 5057, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_359 :
    b6r3a_06b_odBoxOk 3
      ⟨5057, 5089, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_360 :
    b6r3a_06b_odBoxOk 3
      ⟨5089, 5121, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_361 :
    b6r3a_06b_odBoxOk 3
      ⟨5121, 5153, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_362 :
    b6r3a_06b_odBoxOk 3
      ⟨5153, 5185, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_363 :
    b6r3a_06b_odBoxOk 3
      ⟨5185, 5217, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_364 :
    b6r3a_06b_odBoxOk 3
      ⟨5217, 5249, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_365 :
    b6r3a_06b_odBoxOk 3
      ⟨5249, 5281, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_366 :
    b6r3a_06b_odBoxOk 3
      ⟨5281, 5313, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_367 :
    b6r3a_06b_odBoxOk 3
      ⟨5313, 5345, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_368 :
    b6r3a_06b_odBoxOk 3
      ⟨5345, 5377, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_369 :
    b6r3a_06b_odBoxOk 3
      ⟨5377, 5409, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_370 :
    b6r3a_06b_odBoxOk 3
      ⟨5409, 5441, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_371 :
    b6r3a_06b_odBoxOk 3
      ⟨5441, 5473, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_372 :
    b6r3a_06b_odBoxOk 3
      ⟨5473, 5505, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_373 :
    b6r3a_06b_odBoxOk 3
      ⟨5505, 5569, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_374 :
    b6r3a_06b_odBoxOk 3
      ⟨5569, 5633, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_375 :
    b6r3a_06b_odBoxOk 3
      ⟨5633, 5697, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_376 :
    b6r3a_06b_odBoxOk 3
      ⟨5697, 5761, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_377 :
    b6r3a_06b_odBoxOk 3
      ⟨5761, 5825, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_378 :
    b6r3a_06b_odBoxOk 3
      ⟨5825, 5889, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_379 :
    b6r3a_06b_odBoxOk 3
      ⟨5889, 5953, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_380 :
    b6r3a_06b_odBoxOk 3
      ⟨5953, 6017, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_381 :
    b6r3a_06b_odBoxOk 3
      ⟨6017, 6081, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_382 :
    b6r3a_06b_odBoxOk 3
      ⟨6081, 6145, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_383 :
    b6r3a_06b_odBoxOk 3
      ⟨6145, 6209, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_384 :
    b6r3a_06b_odBoxOk 3
      ⟨6209, 6273, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_385 :
    b6r3a_06b_odBoxOk 3
      ⟨6273, 6337, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_386 :
    b6r3a_06b_odBoxOk 3
      ⟨6337, 6401, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_387 :
    b6r3a_06b_odBoxOk 3
      ⟨6401, 6465, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_388 :
    b6r3a_06b_odBoxOk 3
      ⟨6465, 6529, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_389 :
    b6r3a_06b_odBoxOk 3
      ⟨6529, 6593, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_390 :
    b6r3a_06b_odBoxOk 3
      ⟨6593, 6657, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_391 :
    b6r3a_06b_odBoxOk 3
      ⟨6657, 6785, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_392 :
    b6r3a_06b_odBoxOk 3
      ⟨6785, 6913, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_393 :
    b6r3a_06b_odBoxOk 3
      ⟨6913, 7041, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_394 :
    b6r3a_06b_odBoxOk 3
      ⟨7041, 7169, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_395 :
    b6r3a_06b_odBoxOk 3
      ⟨7169, 7297, 512, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_396 :
    b6r3a_06b_odBoxOk 3
      ⟨7297, 7425, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_397 :
    b6r3a_06b_odBoxOk 3
      ⟨7425, 7553, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_398 :
    b6r3a_06b_odBoxOk 3
      ⟨7553, 7681, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_399 :
    b6r3a_06b_odBoxOk 3
      ⟨7681, 7809, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_400 :
    b6r3a_06b_odBoxOk 3
      ⟨7809, 7937, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_401 :
    b6r3a_06b_odBoxOk 3
      ⟨7937, 8065, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_402 :
    b6r3a_06b_odBoxOk 3
      ⟨8065, 8193, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_403 :
    b6r3a_06b_odBoxOk 3
      ⟨8193, 8321, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_404 :
    b6r3a_06b_odBoxOk 3
      ⟨8321, 8449, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_405 :
    b6r3a_06b_odBoxOk 3
      ⟨8449, 8577, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_406 :
    b6r3a_06b_odBoxOk 3
      ⟨8577, 8705, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_407 :
    b6r3a_06b_odBoxOk 3
      ⟨8705, 8833, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_408 :
    b6r3a_06b_odBoxOk 3
      ⟨8833, 9089, 512, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_409 :
    b6r3a_06b_odBoxOk 3
      ⟨9089, 9345, 512, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_410 :
    b6r3a_06b_odBoxOk 3
      ⟨9345, 9601, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_411 :
    b6r3a_06b_odBoxOk 3
      ⟨9601, 9857, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_412 :
    b6r3a_06b_odBoxOk 3
      ⟨9857, 10113, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_413 :
    b6r3a_06b_odBoxOk 3
      ⟨10113, 10369, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_414 :
    b6r3a_06b_odBoxOk 3
      ⟨10369, 10625, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_415 :
    b6r3a_06b_odBoxOk 3
      ⟨10625, 10881, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_416 :
    b6r3a_06b_odBoxOk 3
      ⟨10881, 11137, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_417 :
    b6r3a_06b_odBoxOk 3
      ⟨11137, 11393, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_418 :
    b6r3a_06b_odBoxOk 3
      ⟨11393, 11649, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_419 :
    b6r3a_06b_odBoxOk 3
      ⟨11649, 11905, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_420 :
    b6r3a_06b_odBoxOk 3
      ⟨11905, 12161, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_421 :
    b6r3a_06b_odBoxOk 3
      ⟨12161, 12417, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_422 :
    b6r3a_06b_odBoxOk 3
      ⟨12417, 12673, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_423 :
    b6r3a_06b_odBoxOk 3
      ⟨12673, 12929, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_424 :
    b6r3a_06b_odBoxOk 3
      ⟨12929, 13185, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_425 :
    b6r3a_06b_odBoxOk 3
      ⟨13185, 13697, 512, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_426 :
    b6r3a_06b_odBoxOk 3
      ⟨13697, 14209, 512, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_427 :
    b6r3a_06b_odBoxOk 3
      ⟨14209, 14721, 512, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_428 :
    b6r3a_06b_odBoxOk 3
      ⟨14721, 15233, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_429 :
    b6r3a_06b_odBoxOk 3
      ⟨15233, 15745, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_430 :
    b6r3a_06b_odBoxOk 3
      ⟨15745, 16257, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_431 :
    b6r3a_06b_odBoxOk 3
      ⟨16257, 16769, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_432 :
    b6r3a_06b_odBoxOk 3
      ⟨16769, 17281, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_433 :
    b6r3a_06b_odBoxOk 3
      ⟨17281, 17793, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_434 :
    b6r3a_06b_odBoxOk 3
      ⟨17793, 18305, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_435 :
    b6r3a_06b_odBoxOk 3
      ⟨18305, 18817, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_436 :
    b6r3a_06b_odBoxOk 3
      ⟨18817, 19329, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_437 :
    b6r3a_06b_odBoxOk 3
      ⟨19329, 19841, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_438 :
    b6r3a_06b_odBoxOk 3
      ⟨19841, 20353, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_439 :
    b6r3a_06b_odBoxOk 3
      ⟨20353, 20865, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_440 :
    b6r3a_06b_odBoxOk 3
      ⟨20865, 21377, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_441 :
    b6r3a_06b_odBoxOk 3
      ⟨21377, 21889, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_442 :
    b6r3a_06b_odBoxOk 3
      ⟨21889, 22401, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_443 :
    b6r3a_06b_odBoxOk 3
      ⟨22401, 23425, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_444 :
    b6r3a_06b_odBoxOk 3
      ⟨46850, 48001, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_445 :
    b6r3a_06b_odBoxOk 3
      ⟨48001, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 3
      48 1
      2395 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 3
      48 1
      4 1 (b6r3a_06b_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_59 <|
  hr
private theorem b6r3a_06b_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 3
      48 1
      2997 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 3
      48 1
      2395 512 (b6r3a_06b_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_119 <|
  hr
private theorem b6r3a_06b_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 3
      48 1
      3573 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 3
      48 1
      2997 512 (b6r3a_06b_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_179 <|
  hr
private theorem b6r3a_06b_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 3
      48 1
      4053 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 3
      48 1
      3573 512 (b6r3a_06b_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_239 <|
  hr
private theorem b6r3a_06b_od3_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 3
      48 1
      4333 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 3
      48 1
      4053 512 (b6r3a_06b_od3_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_299 <|
  hr
private theorem b6r3a_06b_od3_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 3
      48 1
      5089 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 3
      48 1
      4333 512 (b6r3a_06b_od3_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_359 <|
  hr
private theorem b6r3a_06b_od3_ok_s6 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 3
      48 1
      11905 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 3
      48 1
      5089 512 (b6r3a_06b_od3_boxes_c6 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_362 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_363 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_364 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_365 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_366 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_367 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_368 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_369 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_370 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_371 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_372 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_373 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_374 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_375 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_376 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_377 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_378 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_379 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_380 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_381 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_382 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_383 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_384 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_385 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_386 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_387 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_388 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_389 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_390 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_391 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_392 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_393 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_394 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_395 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_396 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_397 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_398 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_399 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_400 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_401 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_402 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_403 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_404 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_405 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_406 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_407 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_408 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_409 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_410 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_411 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_412 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_413 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_414 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_415 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_416 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_417 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_418 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_419 <|
  hr
private theorem b6r3a_06b_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 3
      48 1
      11905 512 b6r3a_06b_od3_boxes_c7 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_420 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_421 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_422 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_423 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_424 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_425 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_426 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_427 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_428 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_429 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_430 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_431 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_432 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_433 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_434 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_435 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_436 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_437 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_438 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_439 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_440 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_441 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_442 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_443 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_444 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od3_445 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r3a_06b_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 3
      48 1
      4 1 b6r3a_06b_od3_boxes = true :=
  b6r3a_06b_od3_ok_s0 <|
  b6r3a_06b_od3_ok_s1 <|
  b6r3a_06b_od3_ok_s2 <|
  b6r3a_06b_od3_ok_s3 <|
  b6r3a_06b_od3_ok_s4 <|
  b6r3a_06b_od3_ok_s5 <|
  b6r3a_06b_od3_ok_s6 <|
  b6r3a_06b_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
