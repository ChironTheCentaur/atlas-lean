/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T05L00bCore

/-!
# Mixed Odd Chunk 3 for `[0.51675,0.517]x[1.39225,1.3925]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t05l_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05l_00b_od3_0 :
    m9t05l_00b_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_1 :
    m9t05l_00b_odBoxOk 3
      ⟨257, 259, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_2 :
    m9t05l_00b_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_3 :
    m9t05l_00b_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_4 :
    m9t05l_00b_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_5 :
    m9t05l_00b_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_6 :
    m9t05l_00b_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_7 :
    m9t05l_00b_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_8 :
    m9t05l_00b_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_9 :
    m9t05l_00b_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_10 :
    m9t05l_00b_odBoxOk 3
      ⟨275, 277, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_11 :
    m9t05l_00b_odBoxOk 3
      ⟨277, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_12 :
    m9t05l_00b_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_13 :
    m9t05l_00b_odBoxOk 3
      ⟨281, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_14 :
    m9t05l_00b_odBoxOk 3
      ⟨283, 285, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_15 :
    m9t05l_00b_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_16 :
    m9t05l_00b_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_17 :
    m9t05l_00b_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_18 :
    m9t05l_00b_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_19 :
    m9t05l_00b_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_20 :
    m9t05l_00b_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_21 :
    m9t05l_00b_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_22 :
    m9t05l_00b_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_23 :
    m9t05l_00b_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_24 :
    m9t05l_00b_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_25 :
    m9t05l_00b_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_26 :
    m9t05l_00b_odBoxOk 3
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_27 :
    m9t05l_00b_odBoxOk 3
      ⟨585, 586, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_28 :
    m9t05l_00b_odBoxOk 3
      ⟨1172, 1173, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_29 :
    m9t05l_00b_odBoxOk 3
      ⟨1173, 1174, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_30 :
    m9t05l_00b_odBoxOk 3
      ⟨1174, 1175, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_31 :
    m9t05l_00b_odBoxOk 3
      ⟨1175, 1176, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_32 :
    m9t05l_00b_odBoxOk 3
      ⟨1176, 1177, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_33 :
    m9t05l_00b_odBoxOk 3
      ⟨1177, 1178, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_34 :
    m9t05l_00b_odBoxOk 3
      ⟨1178, 1179, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_35 :
    m9t05l_00b_odBoxOk 3
      ⟨1179, 1180, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_36 :
    m9t05l_00b_odBoxOk 3
      ⟨1180, 1181, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_37 :
    m9t05l_00b_odBoxOk 3
      ⟨2362, 2363, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_38 :
    m9t05l_00b_odBoxOk 3
      ⟨2363, 2364, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_39 :
    m9t05l_00b_odBoxOk 3
      ⟨2364, 2365, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_40 :
    m9t05l_00b_odBoxOk 3
      ⟨2365, 2366, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_41 :
    m9t05l_00b_odBoxOk 3
      ⟨2366, 2367, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_42 :
    m9t05l_00b_odBoxOk 3
      ⟨2367, 2368, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_43 :
    m9t05l_00b_odBoxOk 3
      ⟨4736, 4737, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_44 :
    m9t05l_00b_odBoxOk 3
      ⟨4737, 4738, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_45 :
    m9t05l_00b_odBoxOk 3
      ⟨4738, 4739, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_46 :
    m9t05l_00b_odBoxOk 3
      ⟨4739, 4740, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_47 :
    m9t05l_00b_odBoxOk 3
      ⟨4740, 4741, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_48 :
    m9t05l_00b_odBoxOk 3
      ⟨4741, 4742, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_49 :
    m9t05l_00b_odBoxOk 3
      ⟨4742, 4743, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_50 :
    m9t05l_00b_odBoxOk 3
      ⟨4743, 4744, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_51 :
    m9t05l_00b_odBoxOk 3
      ⟨4744, 4745, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_52 :
    m9t05l_00b_odBoxOk 3
      ⟨4745, 4746, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_53 :
    m9t05l_00b_odBoxOk 3
      ⟨2373, 2374, 512, 50, 20, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_54 :
    m9t05l_00b_odBoxOk 3
      ⟨2374, 2375, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_55 :
    m9t05l_00b_odBoxOk 3
      ⟨2375, 2376, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_56 :
    m9t05l_00b_odBoxOk 3
      ⟨2376, 2377, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_57 :
    m9t05l_00b_odBoxOk 3
      ⟨2377, 2378, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_58 :
    m9t05l_00b_odBoxOk 3
      ⟨2378, 2379, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_59 :
    m9t05l_00b_odBoxOk 3
      ⟨2379, 2381, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_60 :
    m9t05l_00b_odBoxOk 3
      ⟨2381, 2383, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_61 :
    m9t05l_00b_odBoxOk 3
      ⟨2383, 2385, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_62 :
    m9t05l_00b_odBoxOk 3
      ⟨2385, 2387, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_63 :
    m9t05l_00b_odBoxOk 3
      ⟨2387, 2389, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_64 :
    m9t05l_00b_odBoxOk 3
      ⟨2389, 2391, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_65 :
    m9t05l_00b_odBoxOk 3
      ⟨2391, 2393, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_66 :
    m9t05l_00b_odBoxOk 3
      ⟨2393, 2397, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_67 :
    m9t05l_00b_odBoxOk 3
      ⟨2397, 2401, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_68 :
    m9t05l_00b_odBoxOk 3
      ⟨2401, 2405, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_69 :
    m9t05l_00b_odBoxOk 3
      ⟨2405, 2409, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_70 :
    m9t05l_00b_odBoxOk 3
      ⟨2409, 2413, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_71 :
    m9t05l_00b_odBoxOk 3
      ⟨2413, 2417, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_72 :
    m9t05l_00b_odBoxOk 3
      ⟨2417, 2421, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_73 :
    m9t05l_00b_odBoxOk 3
      ⟨2421, 2425, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_74 :
    m9t05l_00b_odBoxOk 3
      ⟨2425, 2429, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_75 :
    m9t05l_00b_odBoxOk 3
      ⟨2429, 2433, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_76 :
    m9t05l_00b_odBoxOk 3
      ⟨2433, 2441, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_77 :
    m9t05l_00b_odBoxOk 3
      ⟨2441, 2449, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_78 :
    m9t05l_00b_odBoxOk 3
      ⟨2449, 2457, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_79 :
    m9t05l_00b_odBoxOk 3
      ⟨2457, 2465, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_80 :
    m9t05l_00b_odBoxOk 3
      ⟨2465, 2473, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_81 :
    m9t05l_00b_odBoxOk 3
      ⟨2473, 2481, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_82 :
    m9t05l_00b_odBoxOk 3
      ⟨2481, 2489, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_83 :
    m9t05l_00b_odBoxOk 3
      ⟨2489, 2497, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_84 :
    m9t05l_00b_odBoxOk 3
      ⟨2497, 2505, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_85 :
    m9t05l_00b_odBoxOk 3
      ⟨2505, 2513, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_86 :
    m9t05l_00b_odBoxOk 3
      ⟨2513, 2521, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_87 :
    m9t05l_00b_odBoxOk 3
      ⟨2521, 2529, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_88 :
    m9t05l_00b_odBoxOk 3
      ⟨2529, 2537, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_89 :
    m9t05l_00b_odBoxOk 3
      ⟨2537, 2545, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_90 :
    m9t05l_00b_odBoxOk 3
      ⟨2545, 2561, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_91 :
    m9t05l_00b_odBoxOk 3
      ⟨2561, 2577, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_92 :
    m9t05l_00b_odBoxOk 3
      ⟨2577, 2593, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_93 :
    m9t05l_00b_odBoxOk 3
      ⟨2593, 2609, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_94 :
    m9t05l_00b_odBoxOk 3
      ⟨2609, 2625, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_95 :
    m9t05l_00b_odBoxOk 3
      ⟨2625, 2641, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_96 :
    m9t05l_00b_odBoxOk 3
      ⟨2641, 2657, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_97 :
    m9t05l_00b_odBoxOk 3
      ⟨2657, 2673, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_98 :
    m9t05l_00b_odBoxOk 3
      ⟨2673, 2689, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_99 :
    m9t05l_00b_odBoxOk 3
      ⟨2689, 2705, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_100 :
    m9t05l_00b_odBoxOk 3
      ⟨2705, 2721, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_101 :
    m9t05l_00b_odBoxOk 3
      ⟨2721, 2737, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_102 :
    m9t05l_00b_odBoxOk 3
      ⟨2737, 2753, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_103 :
    m9t05l_00b_odBoxOk 3
      ⟨2753, 2769, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_104 :
    m9t05l_00b_odBoxOk 3
      ⟨2769, 2785, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_105 :
    m9t05l_00b_odBoxOk 3
      ⟨2785, 2801, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_106 :
    m9t05l_00b_odBoxOk 3
      ⟨2801, 2817, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_107 :
    m9t05l_00b_odBoxOk 3
      ⟨2817, 2833, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_108 :
    m9t05l_00b_odBoxOk 3
      ⟨2833, 2849, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_109 :
    m9t05l_00b_odBoxOk 3
      ⟨2849, 2865, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_110 :
    m9t05l_00b_odBoxOk 3
      ⟨2865, 2881, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_111 :
    m9t05l_00b_odBoxOk 3
      ⟨2881, 2897, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_112 :
    m9t05l_00b_odBoxOk 3
      ⟨2897, 2913, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_113 :
    m9t05l_00b_odBoxOk 3
      ⟨2913, 2929, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_114 :
    m9t05l_00b_odBoxOk 3
      ⟨2929, 2945, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_115 :
    m9t05l_00b_odBoxOk 3
      ⟨2945, 2961, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_116 :
    m9t05l_00b_odBoxOk 3
      ⟨2961, 2977, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_117 :
    m9t05l_00b_odBoxOk 3
      ⟨2977, 2993, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_118 :
    m9t05l_00b_odBoxOk 3
      ⟨2993, 3009, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_119 :
    m9t05l_00b_odBoxOk 3
      ⟨3009, 3025, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_120 :
    m9t05l_00b_odBoxOk 3
      ⟨3025, 3033, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_121 :
    m9t05l_00b_odBoxOk 3
      ⟨3033, 3041, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_122 :
    m9t05l_00b_odBoxOk 3
      ⟨3041, 3049, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_123 :
    m9t05l_00b_odBoxOk 3
      ⟨3049, 3057, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_124 :
    m9t05l_00b_odBoxOk 3
      ⟨3057, 3065, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_125 :
    m9t05l_00b_odBoxOk 3
      ⟨3065, 3073, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_126 :
    m9t05l_00b_odBoxOk 3
      ⟨3073, 3081, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_127 :
    m9t05l_00b_odBoxOk 3
      ⟨3081, 3089, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_128 :
    m9t05l_00b_odBoxOk 3
      ⟨3089, 3097, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_129 :
    m9t05l_00b_odBoxOk 3
      ⟨3097, 3105, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_130 :
    m9t05l_00b_odBoxOk 3
      ⟨3105, 3113, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_131 :
    m9t05l_00b_odBoxOk 3
      ⟨3113, 3121, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_132 :
    m9t05l_00b_odBoxOk 3
      ⟨3121, 3129, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_133 :
    m9t05l_00b_odBoxOk 3
      ⟨3129, 3137, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_134 :
    m9t05l_00b_odBoxOk 3
      ⟨3137, 3145, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_135 :
    m9t05l_00b_odBoxOk 3
      ⟨3145, 3153, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_136 :
    m9t05l_00b_odBoxOk 3
      ⟨3153, 3161, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_137 :
    m9t05l_00b_odBoxOk 3
      ⟨3161, 3169, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_138 :
    m9t05l_00b_odBoxOk 3
      ⟨3169, 3177, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_139 :
    m9t05l_00b_odBoxOk 3
      ⟨3177, 3185, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_140 :
    m9t05l_00b_odBoxOk 3
      ⟨3185, 3193, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_141 :
    m9t05l_00b_odBoxOk 3
      ⟨3193, 3201, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_142 :
    m9t05l_00b_odBoxOk 3
      ⟨3201, 3209, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_143 :
    m9t05l_00b_odBoxOk 3
      ⟨3209, 3225, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_144 :
    m9t05l_00b_odBoxOk 3
      ⟨3225, 3241, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_145 :
    m9t05l_00b_odBoxOk 3
      ⟨3241, 3257, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_146 :
    m9t05l_00b_odBoxOk 3
      ⟨3257, 3273, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_147 :
    m9t05l_00b_odBoxOk 3
      ⟨3273, 3289, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_148 :
    m9t05l_00b_odBoxOk 3
      ⟨3289, 3305, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_149 :
    m9t05l_00b_odBoxOk 3
      ⟨3305, 3321, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_150 :
    m9t05l_00b_odBoxOk 3
      ⟨3321, 3337, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_151 :
    m9t05l_00b_odBoxOk 3
      ⟨3337, 3353, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_152 :
    m9t05l_00b_odBoxOk 3
      ⟨3353, 3369, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_153 :
    m9t05l_00b_odBoxOk 3
      ⟨3369, 3385, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_154 :
    m9t05l_00b_odBoxOk 3
      ⟨3385, 3401, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_155 :
    m9t05l_00b_odBoxOk 3
      ⟨3401, 3417, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_156 :
    m9t05l_00b_odBoxOk 3
      ⟨3417, 3433, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_157 :
    m9t05l_00b_odBoxOk 3
      ⟨3433, 3465, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_158 :
    m9t05l_00b_odBoxOk 3
      ⟨3465, 3497, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_159 :
    m9t05l_00b_odBoxOk 3
      ⟨3497, 3529, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_160 :
    m9t05l_00b_odBoxOk 3
      ⟨3529, 3561, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_161 :
    m9t05l_00b_odBoxOk 3
      ⟨3561, 3593, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_162 :
    m9t05l_00b_odBoxOk 3
      ⟨3593, 3625, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_163 :
    m9t05l_00b_odBoxOk 3
      ⟨3625, 3657, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_164 :
    m9t05l_00b_odBoxOk 3
      ⟨3657, 3689, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_165 :
    m9t05l_00b_odBoxOk 3
      ⟨3689, 3721, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_166 :
    m9t05l_00b_odBoxOk 3
      ⟨3721, 3753, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_167 :
    m9t05l_00b_odBoxOk 3
      ⟨3753, 3785, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_168 :
    m9t05l_00b_odBoxOk 3
      ⟨3785, 3817, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_169 :
    m9t05l_00b_odBoxOk 3
      ⟨3817, 3849, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_170 :
    m9t05l_00b_odBoxOk 3
      ⟨3849, 3881, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_171 :
    m9t05l_00b_odBoxOk 3
      ⟨3881, 3945, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_172 :
    m9t05l_00b_odBoxOk 3
      ⟨3945, 4009, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_173 :
    m9t05l_00b_odBoxOk 3
      ⟨4009, 4073, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_174 :
    m9t05l_00b_odBoxOk 3
      ⟨4073, 4137, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_175 :
    m9t05l_00b_odBoxOk 3
      ⟨4137, 4201, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_176 :
    m9t05l_00b_odBoxOk 3
      ⟨4201, 4265, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_177 :
    m9t05l_00b_odBoxOk 3
      ⟨4265, 4329, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_178 :
    m9t05l_00b_odBoxOk 3
      ⟨4329, 4393, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_179 :
    m9t05l_00b_odBoxOk 3
      ⟨4393, 4457, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_180 :
    m9t05l_00b_odBoxOk 3
      ⟨4457, 4521, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_181 :
    m9t05l_00b_odBoxOk 3
      ⟨4521, 4585, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_182 :
    m9t05l_00b_odBoxOk 3
      ⟨4585, 4649, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_183 :
    m9t05l_00b_odBoxOk 3
      ⟨4649, 4713, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_184 :
    m9t05l_00b_odBoxOk 3
      ⟨4713, 4777, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_185 :
    m9t05l_00b_odBoxOk 3
      ⟨4777, 4841, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_186 :
    m9t05l_00b_odBoxOk 3
      ⟨4841, 4969, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_187 :
    m9t05l_00b_odBoxOk 3
      ⟨4969, 5097, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_188 :
    m9t05l_00b_odBoxOk 3
      ⟨5097, 5225, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_189 :
    m9t05l_00b_odBoxOk 3
      ⟨5225, 5353, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_190 :
    m9t05l_00b_odBoxOk 3
      ⟨5353, 5481, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_191 :
    m9t05l_00b_odBoxOk 3
      ⟨5481, 5609, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_192 :
    m9t05l_00b_odBoxOk 3
      ⟨5609, 5737, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_193 :
    m9t05l_00b_odBoxOk 3
      ⟨5737, 5865, 512, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_194 :
    m9t05l_00b_odBoxOk 3
      ⟨5865, 5993, 512, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_195 :
    m9t05l_00b_odBoxOk 3
      ⟨5993, 6121, 512, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_196 :
    m9t05l_00b_odBoxOk 3
      ⟨6121, 6249, 512, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_197 :
    m9t05l_00b_odBoxOk 3
      ⟨6249, 6377, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_198 :
    m9t05l_00b_odBoxOk 3
      ⟨6377, 6505, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_199 :
    m9t05l_00b_odBoxOk 3
      ⟨6505, 6761, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_200 :
    m9t05l_00b_odBoxOk 3
      ⟨6761, 7017, 512, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_201 :
    m9t05l_00b_odBoxOk 3
      ⟨7017, 7273, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_202 :
    m9t05l_00b_odBoxOk 3
      ⟨7273, 7529, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_203 :
    m9t05l_00b_odBoxOk 3
      ⟨7529, 7785, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_204 :
    m9t05l_00b_odBoxOk 3
      ⟨7785, 8041, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_205 :
    m9t05l_00b_odBoxOk 3
      ⟨8041, 8297, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_206 :
    m9t05l_00b_odBoxOk 3
      ⟨8297, 8553, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_207 :
    m9t05l_00b_odBoxOk 3
      ⟨8553, 8809, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_208 :
    m9t05l_00b_odBoxOk 3
      ⟨8809, 9065, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_209 :
    m9t05l_00b_odBoxOk 3
      ⟨9065, 9321, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_210 :
    m9t05l_00b_odBoxOk 3
      ⟨9321, 9833, 512, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_211 :
    m9t05l_00b_odBoxOk 3
      ⟨9833, 10345, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_212 :
    m9t05l_00b_odBoxOk 3
      ⟨10345, 10857, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_213 :
    m9t05l_00b_odBoxOk 3
      ⟨10857, 11369, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_214 :
    m9t05l_00b_odBoxOk 3
      ⟨11369, 11881, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_215 :
    m9t05l_00b_odBoxOk 3
      ⟨11881, 12393, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_216 :
    m9t05l_00b_odBoxOk 3
      ⟨12393, 12905, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_217 :
    m9t05l_00b_odBoxOk 3
      ⟨12905, 13417, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_218 :
    m9t05l_00b_odBoxOk 3
      ⟨13417, 13929, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_219 :
    m9t05l_00b_odBoxOk 3
      ⟨13929, 14441, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_220 :
    m9t05l_00b_odBoxOk 3
      ⟨14441, 15465, 512, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_221 :
    m9t05l_00b_odBoxOk 3
      ⟨15465, 16489, 512, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_222 :
    m9t05l_00b_odBoxOk 3
      ⟨16489, 17513, 512, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_223 :
    m9t05l_00b_odBoxOk 3
      ⟨17513, 18537, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_224 :
    m9t05l_00b_odBoxOk 3
      ⟨18537, 19561, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_225 :
    m9t05l_00b_odBoxOk 3
      ⟨19561, 20585, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_226 :
    m9t05l_00b_odBoxOk 3
      ⟨20585, 21609, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_227 :
    m9t05l_00b_odBoxOk 3
      ⟨21609, 22633, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_228 :
    m9t05l_00b_odBoxOk 3
      ⟨45266, 47209, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_229 :
    m9t05l_00b_odBoxOk 3
      ⟨47209, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 3
      48 1
      2381 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 3
      48 1
      4 1 (m9t05l_00b_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_59 <|
  hr
private theorem m9t05l_00b_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 3
      48 1
      3025 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 3
      48 1
      2381 512 (m9t05l_00b_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_119 <|
  hr
private theorem m9t05l_00b_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 3
      48 1
      4457 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 3
      48 1
      3025 512 (m9t05l_00b_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_179 <|
  hr
private theorem m9t05l_00b_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 3
      48 1
      4457 512 m9t05l_00b_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od3_229 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t05l_00b_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 3
      48 1
      4 1 m9t05l_00b_od3_boxes = true :=
  m9t05l_00b_od3_ok_s0 <|
  m9t05l_00b_od3_ok_s1 <|
  m9t05l_00b_od3_ok_s2 <|
  m9t05l_00b_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
