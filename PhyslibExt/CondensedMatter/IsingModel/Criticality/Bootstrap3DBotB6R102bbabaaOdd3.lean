/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaCore

/-!
# Mixed Odd Chunk 3 for `[0.518312,0.518356]x[1.3965,1.396625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r1_02bbabaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_02bbabaa_od3_0 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_1 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_2 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_3 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_4 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_5 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_6 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_7 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_8 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_9 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_10 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_11 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_12 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_13 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨141, 142, 32, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_14 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_15 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_16 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_17 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_18 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_19 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_20 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_21 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_22 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_23 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_24 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_25 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_26 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_27 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_28 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_29 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨1174, 1175, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_30 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨1175, 1176, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_31 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_32 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨1177, 1178, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_33 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨1178, 1179, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_34 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_35 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_36 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨1181, 1182, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_37 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_38 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨1183, 1184, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_39 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨1184, 1185, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_40 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2370, 2371, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_41 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2371, 2372, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_42 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2372, 2373, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_43 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2373, 2374, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_44 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2374, 2375, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_45 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2375, 2376, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_46 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2376, 2377, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_47 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2377, 2378, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_48 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2378, 2379, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_49 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2379, 2380, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_50 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2380, 2381, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_51 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2381, 2382, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_52 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2382, 2383, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_53 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2383, 2384, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_54 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2384, 2385, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_55 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2385, 2387, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_56 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2387, 2389, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_57 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2389, 2391, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_58 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2391, 2393, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_59 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2393, 2395, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_60 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2395, 2397, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_61 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2397, 2399, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_62 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2399, 2401, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_63 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2401, 2405, 512, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_64 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2405, 2409, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_65 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2409, 2413, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_66 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2413, 2417, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_67 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2417, 2421, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_68 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2421, 2425, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_69 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2425, 2429, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_70 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2429, 2433, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_71 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2433, 2437, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_72 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2437, 2441, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_73 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2441, 2445, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_74 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2445, 2453, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_75 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2453, 2461, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_76 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2461, 2469, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_77 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2469, 2477, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_78 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2477, 2485, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_79 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2485, 2493, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_80 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2493, 2501, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_81 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2501, 2509, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_82 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2509, 2517, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_83 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2517, 2525, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_84 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2525, 2533, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_85 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2533, 2541, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_86 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2541, 2549, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_87 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2549, 2557, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_88 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2557, 2565, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_89 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2565, 2581, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_90 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2581, 2597, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_91 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2597, 2613, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_92 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2613, 2629, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_93 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2629, 2645, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_94 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2645, 2661, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_95 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2661, 2677, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_96 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2677, 2693, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_97 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2693, 2709, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_98 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2709, 2725, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_99 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2725, 2741, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_100 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2741, 2757, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_101 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2757, 2773, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_102 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2773, 2789, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_103 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2789, 2805, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_104 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2805, 2821, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_105 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2821, 2837, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_106 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2837, 2853, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_107 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2853, 2869, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_108 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2869, 2885, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_109 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2885, 2901, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_110 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2901, 2917, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_111 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2917, 2933, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_112 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2933, 2949, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_113 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2949, 2965, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_114 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2965, 2981, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_115 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2981, 2997, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_116 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨2997, 3013, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_117 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3013, 3029, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_118 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3029, 3045, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_119 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3045, 3061, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_120 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3061, 3077, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_121 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3077, 3093, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_122 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3093, 3109, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_123 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3109, 3125, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_124 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3125, 3141, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_125 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3141, 3157, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_126 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3157, 3173, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_127 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3173, 3189, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_128 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3189, 3205, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_129 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3205, 3221, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_130 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3221, 3237, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_131 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3237, 3253, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_132 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3253, 3269, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_133 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3269, 3285, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_134 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3285, 3301, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_135 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3301, 3317, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_136 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3317, 3325, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_137 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3325, 3333, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_138 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3333, 3341, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_139 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3341, 3349, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_140 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3349, 3357, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_141 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3357, 3365, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_142 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3365, 3373, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_143 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3373, 3381, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_144 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3381, 3389, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_145 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3389, 3397, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_146 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3397, 3405, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_147 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3405, 3413, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_148 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3413, 3421, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_149 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3421, 3429, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_150 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3429, 3437, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_151 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3437, 3445, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_152 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3445, 3453, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_153 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3453, 3461, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_154 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3461, 3469, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_155 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3469, 3477, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_156 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3477, 3485, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_157 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3485, 3493, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_158 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3493, 3501, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_159 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3501, 3509, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_160 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3509, 3517, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_161 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3517, 3525, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_162 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3525, 3533, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_163 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3533, 3541, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_164 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3541, 3549, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_165 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3549, 3557, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_166 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3557, 3561, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_167 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3561, 3565, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_168 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3565, 3569, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_169 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3569, 3573, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_170 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3573, 3577, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_171 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3577, 3581, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_172 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3581, 3585, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_173 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3585, 3589, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_174 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3589, 3593, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_175 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3593, 3597, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_176 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3597, 3601, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_177 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3601, 3605, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_178 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3605, 3609, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_179 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3609, 3613, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_180 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3613, 3617, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_181 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3617, 3621, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_182 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3621, 3625, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_183 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3625, 3629, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_184 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3629, 3633, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_185 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3633, 3637, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_186 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3637, 3641, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_187 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3641, 3645, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_188 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3645, 3649, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_189 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3649, 3653, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_190 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3653, 3657, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_191 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3657, 3661, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_192 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3661, 3665, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_193 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3665, 3669, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_194 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3669, 3673, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_195 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3673, 3677, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_196 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3677, 3681, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_197 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3681, 3685, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_198 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3685, 3689, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_199 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3689, 3693, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_200 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3693, 3697, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_201 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3697, 3701, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_202 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3701, 3705, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_203 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3705, 3709, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_204 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3709, 3713, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_205 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3713, 3717, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_206 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3717, 3721, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_207 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3721, 3725, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_208 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3725, 3729, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_209 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3729, 3733, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_210 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3733, 3741, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_211 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3741, 3749, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_212 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3749, 3757, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_213 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3757, 3765, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_214 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3765, 3773, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_215 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3773, 3781, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_216 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3781, 3789, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_217 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3789, 3797, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_218 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3797, 3805, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_219 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3805, 3813, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_220 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3813, 3821, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_221 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3821, 3829, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_222 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3829, 3837, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_223 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3837, 3845, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_224 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3845, 3853, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_225 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3853, 3861, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_226 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3861, 3869, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_227 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3869, 3877, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_228 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3877, 3885, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_229 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3885, 3893, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_230 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3893, 3901, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_231 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3901, 3909, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_232 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3909, 3917, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_233 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3917, 3925, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_234 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3925, 3933, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_235 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3933, 3941, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_236 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3941, 3949, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_237 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3949, 3965, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_238 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3965, 3981, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_239 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3981, 3997, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_240 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨3997, 4013, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_241 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4013, 4029, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_242 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4029, 4045, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_243 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4045, 4061, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_244 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4061, 4077, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_245 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4077, 4093, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_246 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4093, 4109, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_247 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4109, 4125, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_248 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4125, 4141, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_249 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4141, 4157, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_250 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4157, 4173, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_251 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4173, 4189, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_252 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4189, 4205, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_253 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4205, 4221, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_254 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4221, 4237, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_255 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4237, 4253, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_256 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4253, 4269, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_257 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4269, 4285, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_258 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4285, 4301, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_259 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4301, 4317, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_260 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4317, 4333, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_261 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4333, 4349, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_262 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4349, 4365, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_263 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4365, 4381, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_264 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4381, 4397, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_265 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4397, 4429, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_266 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4429, 4461, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_267 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4461, 4493, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_268 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4493, 4525, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_269 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4525, 4557, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_270 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4557, 4589, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_271 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4589, 4621, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_272 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4621, 4653, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_273 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4653, 4685, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_274 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4685, 4717, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_275 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4717, 4749, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_276 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4749, 4781, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_277 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4781, 4813, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_278 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4813, 4845, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_279 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4845, 4877, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_280 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4877, 4909, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_281 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4909, 4941, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_282 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4941, 4973, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_283 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨4973, 5005, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_284 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨5005, 5037, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_285 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨5037, 5069, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_286 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨5069, 5101, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_287 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨5101, 5133, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_288 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨5133, 5197, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_289 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨5197, 5261, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_290 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨5261, 5325, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_291 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨5325, 5389, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_292 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨5389, 5453, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_293 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨5453, 5517, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_294 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨5517, 5581, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_295 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨5581, 5645, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_296 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨5645, 5709, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_297 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨5709, 5773, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_298 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨5773, 5837, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_299 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨5837, 5901, 512, 37, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_300 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨5901, 5965, 512, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_301 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨5965, 6029, 512, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_302 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨6029, 6093, 512, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_303 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨6093, 6157, 512, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_304 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨6157, 6221, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_305 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨6221, 6285, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_306 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨6285, 6413, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_307 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨6413, 6541, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_308 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨6541, 6669, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_309 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨6669, 6797, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_310 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨6797, 6925, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_311 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨6925, 7053, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_312 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨7053, 7181, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_313 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨7181, 7309, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_314 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨7309, 7437, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_315 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨7437, 7565, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_316 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨7565, 7693, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_317 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨7693, 7821, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_318 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨7821, 7949, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_319 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨7949, 8077, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_320 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨8077, 8205, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_321 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨8205, 8333, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_322 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨8333, 8461, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_323 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨8461, 8589, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_324 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨8589, 8845, 512, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_325 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨8845, 9101, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_326 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨9101, 9357, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_327 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨9357, 9613, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_328 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨9613, 9869, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_329 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨9869, 10125, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_330 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨10125, 10381, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_331 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨10381, 10637, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_332 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨10637, 10893, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_333 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨10893, 11149, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_334 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨11149, 11405, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_335 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨11405, 11661, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_336 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨11661, 11917, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_337 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨11917, 12173, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_338 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨12173, 12429, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_339 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨12429, 12685, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_340 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨12685, 12941, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_341 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨12941, 13197, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_342 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨13197, 13709, 512, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_343 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨13709, 14221, 512, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_344 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨14221, 14733, 512, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_345 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨14733, 15245, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_346 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨15245, 15757, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_347 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨15757, 16269, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_348 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨16269, 16781, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_349 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨16781, 17293, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_350 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨17293, 17805, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_351 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨17805, 18317, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_352 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨18317, 18829, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_353 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨18829, 19341, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_354 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19341, 19853, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_355 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19853, 20365, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_356 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨20365, 20877, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_357 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨20877, 21389, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_358 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨21389, 21901, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_359 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨21901, 22413, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_360 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨22413, 22925, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_361 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨22925, 23949, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_362 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨23949, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 3
      48 1
      2395 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 3
      48 1
      4 1 (b6r1_02bbabaa_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_59 <|
  hr
private theorem b6r1_02bbabaa_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 3
      48 1
      3061 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 3
      48 1
      2395 512 (b6r1_02bbabaa_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_119 <|
  hr
private theorem b6r1_02bbabaa_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 3
      48 1
      3613 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 3
      48 1
      3061 512 (b6r1_02bbabaa_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_179 <|
  hr
private theorem b6r1_02bbabaa_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 3
      48 1
      3997 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 3
      48 1
      3613 512 (b6r1_02bbabaa_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_239 <|
  hr
private theorem b6r1_02bbabaa_od3_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 3
      48 1
      5901 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 3
      48 1
      3997 512 (b6r1_02bbabaa_od3_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_299 <|
  hr
private theorem b6r1_02bbabaa_od3_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 3
      48 1
      22413 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 3
      48 1
      5901 512 (b6r1_02bbabaa_od3_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_359 <|
  hr
private theorem b6r1_02bbabaa_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 3
      48 1
      22413 512 b6r1_02bbabaa_od3_boxes_c6 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_362 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_02bbabaa_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 3
      48 1
      4 1 b6r1_02bbabaa_od3_boxes = true :=
  b6r1_02bbabaa_od3_ok_s0 <|
  b6r1_02bbabaa_od3_ok_s1 <|
  b6r1_02bbabaa_od3_ok_s2 <|
  b6r1_02bbabaa_od3_ok_s3 <|
  b6r1_02bbabaa_od3_ok_s4 <|
  b6r1_02bbabaa_od3_ok_s5 <|
  b6r1_02bbabaa_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
