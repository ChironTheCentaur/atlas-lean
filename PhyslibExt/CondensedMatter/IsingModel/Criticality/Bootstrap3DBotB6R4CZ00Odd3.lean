/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4CZ00Core

/-!
# Mixed Odd Chunk 3 for `[0.51735,0.5177]x[1.399,1.3991]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r4cz_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4cz_00_od3_0 :
    b6r4cz_00_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_1 :
    b6r4cz_00_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_2 :
    b6r4cz_00_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_3 :
    b6r4cz_00_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_4 :
    b6r4cz_00_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_5 :
    b6r4cz_00_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_6 :
    b6r4cz_00_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_7 :
    b6r4cz_00_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_8 :
    b6r4cz_00_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_9 :
    b6r4cz_00_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_10 :
    b6r4cz_00_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_11 :
    b6r4cz_00_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_12 :
    b6r4cz_00_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_13 :
    b6r4cz_00_odBoxOk 3
      ⟨141, 142, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_14 :
    b6r4cz_00_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_15 :
    b6r4cz_00_odBoxOk 3
      ⟨143, 144, 32, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_16 :
    b6r4cz_00_odBoxOk 3
      ⟨288, 289, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_17 :
    b6r4cz_00_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_18 :
    b6r4cz_00_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_19 :
    b6r4cz_00_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_20 :
    b6r4cz_00_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_21 :
    b6r4cz_00_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_22 :
    b6r4cz_00_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_23 :
    b6r4cz_00_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_24 :
    b6r4cz_00_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_25 :
    b6r4cz_00_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_26 :
    b6r4cz_00_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_27 :
    b6r4cz_00_odBoxOk 3
      ⟨588, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_28 :
    b6r4cz_00_odBoxOk 3
      ⟨589, 590, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_29 :
    b6r4cz_00_odBoxOk 3
      ⟨1180, 1181, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_30 :
    b6r4cz_00_odBoxOk 3
      ⟨1181, 1182, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_31 :
    b6r4cz_00_odBoxOk 3
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_32 :
    b6r4cz_00_odBoxOk 3
      ⟨1183, 1184, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_33 :
    b6r4cz_00_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_34 :
    b6r4cz_00_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_35 :
    b6r4cz_00_odBoxOk 3
      ⟨2372, 2373, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_36 :
    b6r4cz_00_odBoxOk 3
      ⟨2373, 2374, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_37 :
    b6r4cz_00_odBoxOk 3
      ⟨2374, 2375, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_38 :
    b6r4cz_00_odBoxOk 3
      ⟨2375, 2376, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_39 :
    b6r4cz_00_odBoxOk 3
      ⟨2376, 2377, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_40 :
    b6r4cz_00_odBoxOk 3
      ⟨2377, 2378, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_41 :
    b6r4cz_00_odBoxOk 3
      ⟨2378, 2379, 512, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_42 :
    b6r4cz_00_odBoxOk 3
      ⟨2379, 2380, 512, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_43 :
    b6r4cz_00_odBoxOk 3
      ⟨2380, 2381, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_44 :
    b6r4cz_00_odBoxOk 3
      ⟨2381, 2382, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_45 :
    b6r4cz_00_odBoxOk 3
      ⟨2382, 2383, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_46 :
    b6r4cz_00_odBoxOk 3
      ⟨2383, 2384, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_47 :
    b6r4cz_00_odBoxOk 3
      ⟨2384, 2385, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_48 :
    b6r4cz_00_odBoxOk 3
      ⟨2385, 2387, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_49 :
    b6r4cz_00_odBoxOk 3
      ⟨2387, 2389, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_50 :
    b6r4cz_00_odBoxOk 3
      ⟨2389, 2391, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_51 :
    b6r4cz_00_odBoxOk 3
      ⟨2391, 2393, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_52 :
    b6r4cz_00_odBoxOk 3
      ⟨2393, 2395, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_53 :
    b6r4cz_00_odBoxOk 3
      ⟨2395, 2397, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_54 :
    b6r4cz_00_odBoxOk 3
      ⟨2397, 2401, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_55 :
    b6r4cz_00_odBoxOk 3
      ⟨2401, 2405, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_56 :
    b6r4cz_00_odBoxOk 3
      ⟨2405, 2409, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_57 :
    b6r4cz_00_odBoxOk 3
      ⟨2409, 2413, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_58 :
    b6r4cz_00_odBoxOk 3
      ⟨2413, 2417, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_59 :
    b6r4cz_00_odBoxOk 3
      ⟨2417, 2421, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_60 :
    b6r4cz_00_odBoxOk 3
      ⟨2421, 2425, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_61 :
    b6r4cz_00_odBoxOk 3
      ⟨2425, 2433, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_62 :
    b6r4cz_00_odBoxOk 3
      ⟨2433, 2441, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_63 :
    b6r4cz_00_odBoxOk 3
      ⟨2441, 2449, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_64 :
    b6r4cz_00_odBoxOk 3
      ⟨2449, 2457, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_65 :
    b6r4cz_00_odBoxOk 3
      ⟨2457, 2465, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_66 :
    b6r4cz_00_odBoxOk 3
      ⟨2465, 2473, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_67 :
    b6r4cz_00_odBoxOk 3
      ⟨2473, 2481, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_68 :
    b6r4cz_00_odBoxOk 3
      ⟨2481, 2489, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_69 :
    b6r4cz_00_odBoxOk 3
      ⟨2489, 2497, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_70 :
    b6r4cz_00_odBoxOk 3
      ⟨2497, 2513, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_71 :
    b6r4cz_00_odBoxOk 3
      ⟨2513, 2529, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_72 :
    b6r4cz_00_odBoxOk 3
      ⟨2529, 2545, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_73 :
    b6r4cz_00_odBoxOk 3
      ⟨2545, 2561, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_74 :
    b6r4cz_00_odBoxOk 3
      ⟨2561, 2577, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_75 :
    b6r4cz_00_odBoxOk 3
      ⟨2577, 2593, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_76 :
    b6r4cz_00_odBoxOk 3
      ⟨2593, 2609, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_77 :
    b6r4cz_00_odBoxOk 3
      ⟨2609, 2625, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_78 :
    b6r4cz_00_odBoxOk 3
      ⟨2625, 2641, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_79 :
    b6r4cz_00_odBoxOk 3
      ⟨2641, 2657, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_80 :
    b6r4cz_00_odBoxOk 3
      ⟨2657, 2673, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_81 :
    b6r4cz_00_odBoxOk 3
      ⟨2673, 2689, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_82 :
    b6r4cz_00_odBoxOk 3
      ⟨2689, 2705, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_83 :
    b6r4cz_00_odBoxOk 3
      ⟨2705, 2737, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_84 :
    b6r4cz_00_odBoxOk 3
      ⟨2737, 2769, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_85 :
    b6r4cz_00_odBoxOk 3
      ⟨2769, 2801, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_86 :
    b6r4cz_00_odBoxOk 3
      ⟨2801, 2833, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_87 :
    b6r4cz_00_odBoxOk 3
      ⟨2833, 2865, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_88 :
    b6r4cz_00_odBoxOk 3
      ⟨2865, 2897, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_89 :
    b6r4cz_00_odBoxOk 3
      ⟨2897, 2929, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_90 :
    b6r4cz_00_odBoxOk 3
      ⟨2929, 2961, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_91 :
    b6r4cz_00_odBoxOk 3
      ⟨2961, 2993, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_92 :
    b6r4cz_00_odBoxOk 3
      ⟨2993, 3025, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_93 :
    b6r4cz_00_odBoxOk 3
      ⟨3025, 3057, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_94 :
    b6r4cz_00_odBoxOk 3
      ⟨3057, 3089, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_95 :
    b6r4cz_00_odBoxOk 3
      ⟨3089, 3121, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_96 :
    b6r4cz_00_odBoxOk 3
      ⟨3121, 3153, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_97 :
    b6r4cz_00_odBoxOk 3
      ⟨3153, 3185, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_98 :
    b6r4cz_00_odBoxOk 3
      ⟨3185, 3217, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_99 :
    b6r4cz_00_odBoxOk 3
      ⟨3217, 3249, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_100 :
    b6r4cz_00_odBoxOk 3
      ⟨3249, 3281, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_101 :
    b6r4cz_00_odBoxOk 3
      ⟨3281, 3313, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_102 :
    b6r4cz_00_odBoxOk 3
      ⟨3313, 3345, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_103 :
    b6r4cz_00_odBoxOk 3
      ⟨3345, 3377, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_104 :
    b6r4cz_00_odBoxOk 3
      ⟨3377, 3409, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_105 :
    b6r4cz_00_odBoxOk 3
      ⟨3409, 3441, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_106 :
    b6r4cz_00_odBoxOk 3
      ⟨3441, 3473, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_107 :
    b6r4cz_00_odBoxOk 3
      ⟨3473, 3505, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_108 :
    b6r4cz_00_odBoxOk 3
      ⟨3505, 3537, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_109 :
    b6r4cz_00_odBoxOk 3
      ⟨3537, 3569, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_110 :
    b6r4cz_00_odBoxOk 3
      ⟨3569, 3601, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_111 :
    b6r4cz_00_odBoxOk 3
      ⟨3601, 3633, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_112 :
    b6r4cz_00_odBoxOk 3
      ⟨3633, 3665, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_113 :
    b6r4cz_00_odBoxOk 3
      ⟨3665, 3697, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_114 :
    b6r4cz_00_odBoxOk 3
      ⟨3697, 3729, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_115 :
    b6r4cz_00_odBoxOk 3
      ⟨3729, 3761, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_116 :
    b6r4cz_00_odBoxOk 3
      ⟨3761, 3793, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_117 :
    b6r4cz_00_odBoxOk 3
      ⟨3793, 3825, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_118 :
    b6r4cz_00_odBoxOk 3
      ⟨3825, 3857, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_119 :
    b6r4cz_00_odBoxOk 3
      ⟨3857, 3889, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_120 :
    b6r4cz_00_odBoxOk 3
      ⟨3889, 3921, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_121 :
    b6r4cz_00_odBoxOk 3
      ⟨3921, 3953, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_122 :
    b6r4cz_00_odBoxOk 3
      ⟨3953, 3969, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_123 :
    b6r4cz_00_odBoxOk 3
      ⟨3969, 3985, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_124 :
    b6r4cz_00_odBoxOk 3
      ⟨3985, 4001, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_125 :
    b6r4cz_00_odBoxOk 3
      ⟨4001, 4017, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_126 :
    b6r4cz_00_odBoxOk 3
      ⟨4017, 4033, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_127 :
    b6r4cz_00_odBoxOk 3
      ⟨4033, 4049, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_128 :
    b6r4cz_00_odBoxOk 3
      ⟨4049, 4065, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_129 :
    b6r4cz_00_odBoxOk 3
      ⟨4065, 4081, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_130 :
    b6r4cz_00_odBoxOk 3
      ⟨4081, 4097, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_131 :
    b6r4cz_00_odBoxOk 3
      ⟨4097, 4113, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_132 :
    b6r4cz_00_odBoxOk 3
      ⟨4113, 4129, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_133 :
    b6r4cz_00_odBoxOk 3
      ⟨4129, 4145, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_134 :
    b6r4cz_00_odBoxOk 3
      ⟨4145, 4161, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_135 :
    b6r4cz_00_odBoxOk 3
      ⟨4161, 4177, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_136 :
    b6r4cz_00_odBoxOk 3
      ⟨4177, 4193, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_137 :
    b6r4cz_00_odBoxOk 3
      ⟨4193, 4209, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_138 :
    b6r4cz_00_odBoxOk 3
      ⟨4209, 4225, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_139 :
    b6r4cz_00_odBoxOk 3
      ⟨4225, 4241, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_140 :
    b6r4cz_00_odBoxOk 3
      ⟨4241, 4249, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_141 :
    b6r4cz_00_odBoxOk 3
      ⟨4249, 4257, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_142 :
    b6r4cz_00_odBoxOk 3
      ⟨4257, 4265, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_143 :
    b6r4cz_00_odBoxOk 3
      ⟨4265, 4273, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_144 :
    b6r4cz_00_odBoxOk 3
      ⟨4273, 4281, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_145 :
    b6r4cz_00_odBoxOk 3
      ⟨4281, 4289, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_146 :
    b6r4cz_00_odBoxOk 3
      ⟨4289, 4297, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_147 :
    b6r4cz_00_odBoxOk 3
      ⟨4297, 4305, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_148 :
    b6r4cz_00_odBoxOk 3
      ⟨4305, 4313, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_149 :
    b6r4cz_00_odBoxOk 3
      ⟨4313, 4321, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_150 :
    b6r4cz_00_odBoxOk 3
      ⟨4321, 4329, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_151 :
    b6r4cz_00_odBoxOk 3
      ⟨4329, 4333, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_152 :
    b6r4cz_00_odBoxOk 3
      ⟨4333, 4337, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_153 :
    b6r4cz_00_odBoxOk 3
      ⟨4337, 4341, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_154 :
    b6r4cz_00_odBoxOk 3
      ⟨4341, 4345, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_155 :
    b6r4cz_00_odBoxOk 3
      ⟨4345, 4349, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_156 :
    b6r4cz_00_odBoxOk 3
      ⟨4349, 4353, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_157 :
    b6r4cz_00_odBoxOk 3
      ⟨4353, 4357, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_158 :
    b6r4cz_00_odBoxOk 3
      ⟨4357, 4361, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_159 :
    b6r4cz_00_odBoxOk 3
      ⟨4361, 4365, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_160 :
    b6r4cz_00_odBoxOk 3
      ⟨4365, 4369, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_161 :
    b6r4cz_00_odBoxOk 3
      ⟨4369, 4373, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_162 :
    b6r4cz_00_odBoxOk 3
      ⟨4373, 4377, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_163 :
    b6r4cz_00_odBoxOk 3
      ⟨4377, 4381, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_164 :
    b6r4cz_00_odBoxOk 3
      ⟨4381, 4385, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_165 :
    b6r4cz_00_odBoxOk 3
      ⟨4385, 4389, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_166 :
    b6r4cz_00_odBoxOk 3
      ⟨4389, 4393, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_167 :
    b6r4cz_00_odBoxOk 3
      ⟨4393, 4397, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_168 :
    b6r4cz_00_odBoxOk 3
      ⟨4397, 4405, 512, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_169 :
    b6r4cz_00_odBoxOk 3
      ⟨4405, 4413, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_170 :
    b6r4cz_00_odBoxOk 3
      ⟨4413, 4421, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_171 :
    b6r4cz_00_odBoxOk 3
      ⟨4421, 4429, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_172 :
    b6r4cz_00_odBoxOk 3
      ⟨4429, 4437, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_173 :
    b6r4cz_00_odBoxOk 3
      ⟨4437, 4445, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_174 :
    b6r4cz_00_odBoxOk 3
      ⟨4445, 4453, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_175 :
    b6r4cz_00_odBoxOk 3
      ⟨4453, 4461, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_176 :
    b6r4cz_00_odBoxOk 3
      ⟨4461, 4469, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_177 :
    b6r4cz_00_odBoxOk 3
      ⟨4469, 4477, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_178 :
    b6r4cz_00_odBoxOk 3
      ⟨4477, 4493, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_179 :
    b6r4cz_00_odBoxOk 3
      ⟨4493, 4509, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_180 :
    b6r4cz_00_odBoxOk 3
      ⟨4509, 4525, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_181 :
    b6r4cz_00_odBoxOk 3
      ⟨4525, 4541, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_182 :
    b6r4cz_00_odBoxOk 3
      ⟨4541, 4557, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_183 :
    b6r4cz_00_odBoxOk 3
      ⟨4557, 4573, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_184 :
    b6r4cz_00_odBoxOk 3
      ⟨4573, 4589, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_185 :
    b6r4cz_00_odBoxOk 3
      ⟨4589, 4605, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_186 :
    b6r4cz_00_odBoxOk 3
      ⟨4605, 4621, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_187 :
    b6r4cz_00_odBoxOk 3
      ⟨4621, 4637, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_188 :
    b6r4cz_00_odBoxOk 3
      ⟨4637, 4653, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_189 :
    b6r4cz_00_odBoxOk 3
      ⟨4653, 4669, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_190 :
    b6r4cz_00_odBoxOk 3
      ⟨4669, 4701, 512, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_191 :
    b6r4cz_00_odBoxOk 3
      ⟨4701, 4733, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_192 :
    b6r4cz_00_odBoxOk 3
      ⟨4733, 4765, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_193 :
    b6r4cz_00_odBoxOk 3
      ⟨4765, 4797, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_194 :
    b6r4cz_00_odBoxOk 3
      ⟨4797, 4829, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_195 :
    b6r4cz_00_odBoxOk 3
      ⟨4829, 4861, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_196 :
    b6r4cz_00_odBoxOk 3
      ⟨4861, 4893, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_197 :
    b6r4cz_00_odBoxOk 3
      ⟨4893, 4925, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_198 :
    b6r4cz_00_odBoxOk 3
      ⟨4925, 4957, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_199 :
    b6r4cz_00_odBoxOk 3
      ⟨4957, 4989, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_200 :
    b6r4cz_00_odBoxOk 3
      ⟨4989, 5021, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_201 :
    b6r4cz_00_odBoxOk 3
      ⟨5021, 5053, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_202 :
    b6r4cz_00_odBoxOk 3
      ⟨5053, 5085, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_203 :
    b6r4cz_00_odBoxOk 3
      ⟨5085, 5117, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_204 :
    b6r4cz_00_odBoxOk 3
      ⟨5117, 5149, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_205 :
    b6r4cz_00_odBoxOk 3
      ⟨5149, 5213, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_206 :
    b6r4cz_00_odBoxOk 3
      ⟨5213, 5277, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_207 :
    b6r4cz_00_odBoxOk 3
      ⟨5277, 5341, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_208 :
    b6r4cz_00_odBoxOk 3
      ⟨5341, 5405, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_209 :
    b6r4cz_00_odBoxOk 3
      ⟨5405, 5469, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_210 :
    b6r4cz_00_odBoxOk 3
      ⟨5469, 5533, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_211 :
    b6r4cz_00_odBoxOk 3
      ⟨5533, 5597, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_212 :
    b6r4cz_00_odBoxOk 3
      ⟨5597, 5661, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_213 :
    b6r4cz_00_odBoxOk 3
      ⟨5661, 5725, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_214 :
    b6r4cz_00_odBoxOk 3
      ⟨5725, 5789, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_215 :
    b6r4cz_00_odBoxOk 3
      ⟨5789, 5853, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_216 :
    b6r4cz_00_odBoxOk 3
      ⟨5853, 5917, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_217 :
    b6r4cz_00_odBoxOk 3
      ⟨5917, 5981, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_218 :
    b6r4cz_00_odBoxOk 3
      ⟨5981, 6045, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_219 :
    b6r4cz_00_odBoxOk 3
      ⟨6045, 6109, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_220 :
    b6r4cz_00_odBoxOk 3
      ⟨6109, 6173, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_221 :
    b6r4cz_00_odBoxOk 3
      ⟨6173, 6301, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_222 :
    b6r4cz_00_odBoxOk 3
      ⟨6301, 6429, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_223 :
    b6r4cz_00_odBoxOk 3
      ⟨6429, 6557, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_224 :
    b6r4cz_00_odBoxOk 3
      ⟨6557, 6685, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_225 :
    b6r4cz_00_odBoxOk 3
      ⟨6685, 6813, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_226 :
    b6r4cz_00_odBoxOk 3
      ⟨6813, 6941, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_227 :
    b6r4cz_00_odBoxOk 3
      ⟨6941, 7069, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_228 :
    b6r4cz_00_odBoxOk 3
      ⟨7069, 7197, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_229 :
    b6r4cz_00_odBoxOk 3
      ⟨7197, 7325, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_230 :
    b6r4cz_00_odBoxOk 3
      ⟨7325, 7453, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_231 :
    b6r4cz_00_odBoxOk 3
      ⟨7453, 7581, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_232 :
    b6r4cz_00_odBoxOk 3
      ⟨7581, 7709, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_233 :
    b6r4cz_00_odBoxOk 3
      ⟨7709, 7837, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_234 :
    b6r4cz_00_odBoxOk 3
      ⟨7837, 7965, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_235 :
    b6r4cz_00_odBoxOk 3
      ⟨7965, 8093, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_236 :
    b6r4cz_00_odBoxOk 3
      ⟨8093, 8221, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_237 :
    b6r4cz_00_odBoxOk 3
      ⟨8221, 8477, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_238 :
    b6r4cz_00_odBoxOk 3
      ⟨8477, 8733, 512, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_239 :
    b6r4cz_00_odBoxOk 3
      ⟨8733, 8989, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_240 :
    b6r4cz_00_odBoxOk 3
      ⟨8989, 9245, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_241 :
    b6r4cz_00_odBoxOk 3
      ⟨9245, 9501, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_242 :
    b6r4cz_00_odBoxOk 3
      ⟨9501, 9757, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_243 :
    b6r4cz_00_odBoxOk 3
      ⟨9757, 10013, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_244 :
    b6r4cz_00_odBoxOk 3
      ⟨10013, 10269, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_245 :
    b6r4cz_00_odBoxOk 3
      ⟨10269, 10525, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_246 :
    b6r4cz_00_odBoxOk 3
      ⟨10525, 10781, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_247 :
    b6r4cz_00_odBoxOk 3
      ⟨10781, 11037, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_248 :
    b6r4cz_00_odBoxOk 3
      ⟨11037, 11293, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_249 :
    b6r4cz_00_odBoxOk 3
      ⟨11293, 11549, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_250 :
    b6r4cz_00_odBoxOk 3
      ⟨11549, 11805, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_251 :
    b6r4cz_00_odBoxOk 3
      ⟨11805, 12061, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_252 :
    b6r4cz_00_odBoxOk 3
      ⟨12061, 12317, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_253 :
    b6r4cz_00_odBoxOk 3
      ⟨12317, 12573, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_254 :
    b6r4cz_00_odBoxOk 3
      ⟨12573, 13085, 512, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_255 :
    b6r4cz_00_odBoxOk 3
      ⟨13085, 13597, 512, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_256 :
    b6r4cz_00_odBoxOk 3
      ⟨13597, 14109, 512, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_257 :
    b6r4cz_00_odBoxOk 3
      ⟨14109, 14621, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_258 :
    b6r4cz_00_odBoxOk 3
      ⟨14621, 15133, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_259 :
    b6r4cz_00_odBoxOk 3
      ⟨15133, 15645, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_260 :
    b6r4cz_00_odBoxOk 3
      ⟨15645, 16157, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_261 :
    b6r4cz_00_odBoxOk 3
      ⟨16157, 16669, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_262 :
    b6r4cz_00_odBoxOk 3
      ⟨16669, 17181, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_263 :
    b6r4cz_00_odBoxOk 3
      ⟨17181, 17693, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_264 :
    b6r4cz_00_odBoxOk 3
      ⟨17693, 18205, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_265 :
    b6r4cz_00_odBoxOk 3
      ⟨18205, 18717, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_266 :
    b6r4cz_00_odBoxOk 3
      ⟨18717, 19229, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_267 :
    b6r4cz_00_odBoxOk 3
      ⟨19229, 19741, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_268 :
    b6r4cz_00_odBoxOk 3
      ⟨19741, 20253, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_269 :
    b6r4cz_00_odBoxOk 3
      ⟨20253, 20765, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_270 :
    b6r4cz_00_odBoxOk 3
      ⟨20765, 21277, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_271 :
    b6r4cz_00_odBoxOk 3
      ⟨21277, 21789, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_272 :
    b6r4cz_00_odBoxOk 3
      ⟨21789, 22813, 512, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_273 :
    b6r4cz_00_odBoxOk 3
      ⟨45626, 47389, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_274 :
    b6r4cz_00_odBoxOk 3
      ⟨47389, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 3
      48 1
      2421 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 3
      48 1
      4 1 (b6r4cz_00_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_59 <|
  hr
private theorem b6r4cz_00_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 3
      48 1
      3889 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 3
      48 1
      2421 512 (b6r4cz_00_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_119 <|
  hr
private theorem b6r4cz_00_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 3
      48 1
      4509 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 3
      48 1
      3889 512 (b6r4cz_00_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_179 <|
  hr
private theorem b6r4cz_00_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 3
      48 1
      8989 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 3
      48 1
      4509 512 (b6r4cz_00_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_239 <|
  hr
private theorem b6r4cz_00_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 3
      48 1
      8989 512 b6r4cz_00_od3_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od3_274 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4cz_00_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 3
      48 1
      4 1 b6r4cz_00_od3_boxes = true :=
  b6r4cz_00_od3_ok_s0 <|
  b6r4cz_00_od3_ok_s1 <|
  b6r4cz_00_od3_ok_s2 <|
  b6r4cz_00_od3_ok_s3 <|
  b6r4cz_00_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
