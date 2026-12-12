/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0606bbbCore

/-!
# Mixed Odd Chunk 3 for `[0.51675,0.517]x[1.39525,1.3955]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t06_06bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06_06bbb_od3_0 :
    m9t06_06bbb_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_1 :
    m9t06_06bbb_odBoxOk 3
      ⟨257, 258, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_2 :
    m9t06_06bbb_odBoxOk 3
      ⟨129, 130, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_3 :
    m9t06_06bbb_odBoxOk 3
      ⟨130, 131, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_4 :
    m9t06_06bbb_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_5 :
    m9t06_06bbb_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_6 :
    m9t06_06bbb_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_7 :
    m9t06_06bbb_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_8 :
    m9t06_06bbb_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_9 :
    m9t06_06bbb_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_10 :
    m9t06_06bbb_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_11 :
    m9t06_06bbb_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_12 :
    m9t06_06bbb_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_13 :
    m9t06_06bbb_odBoxOk 3
      ⟨140, 141, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_14 :
    m9t06_06bbb_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_15 :
    m9t06_06bbb_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_16 :
    m9t06_06bbb_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_17 :
    m9t06_06bbb_odBoxOk 3
      ⟨285, 286, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_18 :
    m9t06_06bbb_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_19 :
    m9t06_06bbb_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_20 :
    m9t06_06bbb_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_21 :
    m9t06_06bbb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_22 :
    m9t06_06bbb_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_23 :
    m9t06_06bbb_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_24 :
    m9t06_06bbb_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_25 :
    m9t06_06bbb_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_26 :
    m9t06_06bbb_odBoxOk 3
      ⟨582, 583, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_27 :
    m9t06_06bbb_odBoxOk 3
      ⟨583, 584, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_28 :
    m9t06_06bbb_odBoxOk 3
      ⟨584, 585, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_29 :
    m9t06_06bbb_odBoxOk 3
      ⟨585, 586, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_30 :
    m9t06_06bbb_odBoxOk 3
      ⟨1172, 1173, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_31 :
    m9t06_06bbb_odBoxOk 3
      ⟨1173, 1174, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_32 :
    m9t06_06bbb_odBoxOk 3
      ⟨1174, 1175, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_33 :
    m9t06_06bbb_odBoxOk 3
      ⟨1175, 1176, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_34 :
    m9t06_06bbb_odBoxOk 3
      ⟨1176, 1177, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_35 :
    m9t06_06bbb_odBoxOk 3
      ⟨1177, 1178, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_36 :
    m9t06_06bbb_odBoxOk 3
      ⟨1178, 1179, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_37 :
    m9t06_06bbb_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_38 :
    m9t06_06bbb_odBoxOk 3
      ⟨1180, 1181, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_39 :
    m9t06_06bbb_odBoxOk 3
      ⟨1181, 1182, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_40 :
    m9t06_06bbb_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_41 :
    m9t06_06bbb_odBoxOk 3
      ⟨1183, 1184, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_42 :
    m9t06_06bbb_odBoxOk 3
      ⟨1184, 1185, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_43 :
    m9t06_06bbb_odBoxOk 3
      ⟨2370, 2371, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_44 :
    m9t06_06bbb_odBoxOk 3
      ⟨2371, 2372, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_45 :
    m9t06_06bbb_odBoxOk 3
      ⟨2372, 2373, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_46 :
    m9t06_06bbb_odBoxOk 3
      ⟨2373, 2374, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_47 :
    m9t06_06bbb_odBoxOk 3
      ⟨2374, 2375, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_48 :
    m9t06_06bbb_odBoxOk 3
      ⟨2375, 2376, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_49 :
    m9t06_06bbb_odBoxOk 3
      ⟨2376, 2377, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_50 :
    m9t06_06bbb_odBoxOk 3
      ⟨2377, 2378, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_51 :
    m9t06_06bbb_odBoxOk 3
      ⟨2378, 2379, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_52 :
    m9t06_06bbb_odBoxOk 3
      ⟨2379, 2380, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_53 :
    m9t06_06bbb_odBoxOk 3
      ⟨2380, 2381, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_54 :
    m9t06_06bbb_odBoxOk 3
      ⟨2381, 2382, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_55 :
    m9t06_06bbb_odBoxOk 3
      ⟨2382, 2383, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_56 :
    m9t06_06bbb_odBoxOk 3
      ⟨2383, 2385, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_57 :
    m9t06_06bbb_odBoxOk 3
      ⟨2385, 2387, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_58 :
    m9t06_06bbb_odBoxOk 3
      ⟨2387, 2389, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_59 :
    m9t06_06bbb_odBoxOk 3
      ⟨2389, 2391, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_60 :
    m9t06_06bbb_odBoxOk 3
      ⟨2391, 2393, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_61 :
    m9t06_06bbb_odBoxOk 3
      ⟨2393, 2395, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_62 :
    m9t06_06bbb_odBoxOk 3
      ⟨2395, 2397, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_63 :
    m9t06_06bbb_odBoxOk 3
      ⟨2397, 2399, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_64 :
    m9t06_06bbb_odBoxOk 3
      ⟨2399, 2401, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_65 :
    m9t06_06bbb_odBoxOk 3
      ⟨2401, 2403, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_66 :
    m9t06_06bbb_odBoxOk 3
      ⟨2403, 2405, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_67 :
    m9t06_06bbb_odBoxOk 3
      ⟨2405, 2409, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_68 :
    m9t06_06bbb_odBoxOk 3
      ⟨2409, 2413, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_69 :
    m9t06_06bbb_odBoxOk 3
      ⟨2413, 2417, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_70 :
    m9t06_06bbb_odBoxOk 3
      ⟨2417, 2421, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_71 :
    m9t06_06bbb_odBoxOk 3
      ⟨2421, 2425, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_72 :
    m9t06_06bbb_odBoxOk 3
      ⟨2425, 2429, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_73 :
    m9t06_06bbb_odBoxOk 3
      ⟨2429, 2433, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_74 :
    m9t06_06bbb_odBoxOk 3
      ⟨2433, 2437, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_75 :
    m9t06_06bbb_odBoxOk 3
      ⟨2437, 2441, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_76 :
    m9t06_06bbb_odBoxOk 3
      ⟨2441, 2445, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_77 :
    m9t06_06bbb_odBoxOk 3
      ⟨2445, 2449, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_78 :
    m9t06_06bbb_odBoxOk 3
      ⟨2449, 2453, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_79 :
    m9t06_06bbb_odBoxOk 3
      ⟨2453, 2461, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_80 :
    m9t06_06bbb_odBoxOk 3
      ⟨2461, 2469, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_81 :
    m9t06_06bbb_odBoxOk 3
      ⟨2469, 2477, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_82 :
    m9t06_06bbb_odBoxOk 3
      ⟨2477, 2485, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_83 :
    m9t06_06bbb_odBoxOk 3
      ⟨2485, 2493, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_84 :
    m9t06_06bbb_odBoxOk 3
      ⟨2493, 2501, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_85 :
    m9t06_06bbb_odBoxOk 3
      ⟨2501, 2509, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_86 :
    m9t06_06bbb_odBoxOk 3
      ⟨2509, 2517, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_87 :
    m9t06_06bbb_odBoxOk 3
      ⟨2517, 2525, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_88 :
    m9t06_06bbb_odBoxOk 3
      ⟨2525, 2533, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_89 :
    m9t06_06bbb_odBoxOk 3
      ⟨2533, 2541, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_90 :
    m9t06_06bbb_odBoxOk 3
      ⟨2541, 2549, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_91 :
    m9t06_06bbb_odBoxOk 3
      ⟨2549, 2557, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_92 :
    m9t06_06bbb_odBoxOk 3
      ⟨2557, 2565, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_93 :
    m9t06_06bbb_odBoxOk 3
      ⟨2565, 2573, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_94 :
    m9t06_06bbb_odBoxOk 3
      ⟨2573, 2581, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_95 :
    m9t06_06bbb_odBoxOk 3
      ⟨2581, 2597, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_96 :
    m9t06_06bbb_odBoxOk 3
      ⟨2597, 2613, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_97 :
    m9t06_06bbb_odBoxOk 3
      ⟨2613, 2629, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_98 :
    m9t06_06bbb_odBoxOk 3
      ⟨2629, 2645, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_99 :
    m9t06_06bbb_odBoxOk 3
      ⟨2645, 2661, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_100 :
    m9t06_06bbb_odBoxOk 3
      ⟨2661, 2677, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_101 :
    m9t06_06bbb_odBoxOk 3
      ⟨2677, 2693, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_102 :
    m9t06_06bbb_odBoxOk 3
      ⟨2693, 2709, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_103 :
    m9t06_06bbb_odBoxOk 3
      ⟨2709, 2725, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_104 :
    m9t06_06bbb_odBoxOk 3
      ⟨2725, 2741, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_105 :
    m9t06_06bbb_odBoxOk 3
      ⟨2741, 2757, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_106 :
    m9t06_06bbb_odBoxOk 3
      ⟨2757, 2773, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_107 :
    m9t06_06bbb_odBoxOk 3
      ⟨2773, 2789, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_108 :
    m9t06_06bbb_odBoxOk 3
      ⟨2789, 2805, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_109 :
    m9t06_06bbb_odBoxOk 3
      ⟨2805, 2821, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_110 :
    m9t06_06bbb_odBoxOk 3
      ⟨2821, 2837, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_111 :
    m9t06_06bbb_odBoxOk 3
      ⟨2837, 2853, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_112 :
    m9t06_06bbb_odBoxOk 3
      ⟨2853, 2869, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_113 :
    m9t06_06bbb_odBoxOk 3
      ⟨2869, 2885, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_114 :
    m9t06_06bbb_odBoxOk 3
      ⟨2885, 2901, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_115 :
    m9t06_06bbb_odBoxOk 3
      ⟨2901, 2917, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_116 :
    m9t06_06bbb_odBoxOk 3
      ⟨2917, 2933, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_117 :
    m9t06_06bbb_odBoxOk 3
      ⟨2933, 2949, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_118 :
    m9t06_06bbb_odBoxOk 3
      ⟨2949, 2965, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_119 :
    m9t06_06bbb_odBoxOk 3
      ⟨2965, 2981, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_120 :
    m9t06_06bbb_odBoxOk 3
      ⟨2981, 2997, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_121 :
    m9t06_06bbb_odBoxOk 3
      ⟨2997, 3013, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_122 :
    m9t06_06bbb_odBoxOk 3
      ⟨3013, 3029, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_123 :
    m9t06_06bbb_odBoxOk 3
      ⟨3029, 3045, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_124 :
    m9t06_06bbb_odBoxOk 3
      ⟨3045, 3061, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_125 :
    m9t06_06bbb_odBoxOk 3
      ⟨3061, 3077, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_126 :
    m9t06_06bbb_odBoxOk 3
      ⟨3077, 3093, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_127 :
    m9t06_06bbb_odBoxOk 3
      ⟨3093, 3109, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_128 :
    m9t06_06bbb_odBoxOk 3
      ⟨3109, 3125, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_129 :
    m9t06_06bbb_odBoxOk 3
      ⟨3125, 3141, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_130 :
    m9t06_06bbb_odBoxOk 3
      ⟨3141, 3157, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_131 :
    m9t06_06bbb_odBoxOk 3
      ⟨3157, 3173, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_132 :
    m9t06_06bbb_odBoxOk 3
      ⟨3173, 3189, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_133 :
    m9t06_06bbb_odBoxOk 3
      ⟨3189, 3205, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_134 :
    m9t06_06bbb_odBoxOk 3
      ⟨3205, 3221, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_135 :
    m9t06_06bbb_odBoxOk 3
      ⟨3221, 3237, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_136 :
    m9t06_06bbb_odBoxOk 3
      ⟨3237, 3253, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_137 :
    m9t06_06bbb_odBoxOk 3
      ⟨3253, 3269, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_138 :
    m9t06_06bbb_odBoxOk 3
      ⟨3269, 3285, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_139 :
    m9t06_06bbb_odBoxOk 3
      ⟨3285, 3301, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_140 :
    m9t06_06bbb_odBoxOk 3
      ⟨3301, 3317, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_141 :
    m9t06_06bbb_odBoxOk 3
      ⟨3317, 3333, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_142 :
    m9t06_06bbb_odBoxOk 3
      ⟨3333, 3349, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_143 :
    m9t06_06bbb_odBoxOk 3
      ⟨3349, 3365, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_144 :
    m9t06_06bbb_odBoxOk 3
      ⟨3365, 3381, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_145 :
    m9t06_06bbb_odBoxOk 3
      ⟨3381, 3397, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_146 :
    m9t06_06bbb_odBoxOk 3
      ⟨3397, 3413, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_147 :
    m9t06_06bbb_odBoxOk 3
      ⟨3413, 3429, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_148 :
    m9t06_06bbb_odBoxOk 3
      ⟨3429, 3445, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_149 :
    m9t06_06bbb_odBoxOk 3
      ⟨3445, 3461, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_150 :
    m9t06_06bbb_odBoxOk 3
      ⟨3461, 3477, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_151 :
    m9t06_06bbb_odBoxOk 3
      ⟨3477, 3493, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_152 :
    m9t06_06bbb_odBoxOk 3
      ⟨3493, 3509, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_153 :
    m9t06_06bbb_odBoxOk 3
      ⟨3509, 3525, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_154 :
    m9t06_06bbb_odBoxOk 3
      ⟨3525, 3541, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_155 :
    m9t06_06bbb_odBoxOk 3
      ⟨3541, 3557, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_156 :
    m9t06_06bbb_odBoxOk 3
      ⟨3557, 3573, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_157 :
    m9t06_06bbb_odBoxOk 3
      ⟨3573, 3589, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_158 :
    m9t06_06bbb_odBoxOk 3
      ⟨3589, 3605, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_159 :
    m9t06_06bbb_odBoxOk 3
      ⟨3605, 3621, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_160 :
    m9t06_06bbb_odBoxOk 3
      ⟨3621, 3637, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_161 :
    m9t06_06bbb_odBoxOk 3
      ⟨3637, 3653, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_162 :
    m9t06_06bbb_odBoxOk 3
      ⟨3653, 3669, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_163 :
    m9t06_06bbb_odBoxOk 3
      ⟨3669, 3685, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_164 :
    m9t06_06bbb_odBoxOk 3
      ⟨3685, 3701, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_165 :
    m9t06_06bbb_odBoxOk 3
      ⟨3701, 3717, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_166 :
    m9t06_06bbb_odBoxOk 3
      ⟨3717, 3733, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_167 :
    m9t06_06bbb_odBoxOk 3
      ⟨3733, 3749, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_168 :
    m9t06_06bbb_odBoxOk 3
      ⟨3749, 3765, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_169 :
    m9t06_06bbb_odBoxOk 3
      ⟨3765, 3781, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_170 :
    m9t06_06bbb_odBoxOk 3
      ⟨3781, 3797, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_171 :
    m9t06_06bbb_odBoxOk 3
      ⟨3797, 3813, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_172 :
    m9t06_06bbb_odBoxOk 3
      ⟨3813, 3829, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_173 :
    m9t06_06bbb_odBoxOk 3
      ⟨3829, 3845, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_174 :
    m9t06_06bbb_odBoxOk 3
      ⟨3845, 3861, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_175 :
    m9t06_06bbb_odBoxOk 3
      ⟨3861, 3877, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_176 :
    m9t06_06bbb_odBoxOk 3
      ⟨3877, 3893, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_177 :
    m9t06_06bbb_odBoxOk 3
      ⟨3893, 3909, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_178 :
    m9t06_06bbb_odBoxOk 3
      ⟨3909, 3925, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_179 :
    m9t06_06bbb_odBoxOk 3
      ⟨3925, 3941, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_180 :
    m9t06_06bbb_odBoxOk 3
      ⟨3941, 3957, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_181 :
    m9t06_06bbb_odBoxOk 3
      ⟨3957, 3973, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_182 :
    m9t06_06bbb_odBoxOk 3
      ⟨3973, 3989, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_183 :
    m9t06_06bbb_odBoxOk 3
      ⟨3989, 4005, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_184 :
    m9t06_06bbb_odBoxOk 3
      ⟨4005, 4021, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_185 :
    m9t06_06bbb_odBoxOk 3
      ⟨4021, 4037, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_186 :
    m9t06_06bbb_odBoxOk 3
      ⟨4037, 4053, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_187 :
    m9t06_06bbb_odBoxOk 3
      ⟨4053, 4069, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_188 :
    m9t06_06bbb_odBoxOk 3
      ⟨4069, 4085, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_189 :
    m9t06_06bbb_odBoxOk 3
      ⟨4085, 4101, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_190 :
    m9t06_06bbb_odBoxOk 3
      ⟨4101, 4117, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_191 :
    m9t06_06bbb_odBoxOk 3
      ⟨4117, 4133, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_192 :
    m9t06_06bbb_odBoxOk 3
      ⟨4133, 4149, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_193 :
    m9t06_06bbb_odBoxOk 3
      ⟨4149, 4165, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_194 :
    m9t06_06bbb_odBoxOk 3
      ⟨4165, 4181, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_195 :
    m9t06_06bbb_odBoxOk 3
      ⟨4181, 4197, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_196 :
    m9t06_06bbb_odBoxOk 3
      ⟨4197, 4213, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_197 :
    m9t06_06bbb_odBoxOk 3
      ⟨4213, 4229, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_198 :
    m9t06_06bbb_odBoxOk 3
      ⟨4229, 4245, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_199 :
    m9t06_06bbb_odBoxOk 3
      ⟨4245, 4261, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_200 :
    m9t06_06bbb_odBoxOk 3
      ⟨4261, 4277, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_201 :
    m9t06_06bbb_odBoxOk 3
      ⟨4277, 4293, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_202 :
    m9t06_06bbb_odBoxOk 3
      ⟨4293, 4309, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_203 :
    m9t06_06bbb_odBoxOk 3
      ⟨4309, 4325, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_204 :
    m9t06_06bbb_odBoxOk 3
      ⟨4325, 4341, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_205 :
    m9t06_06bbb_odBoxOk 3
      ⟨4341, 4357, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_206 :
    m9t06_06bbb_odBoxOk 3
      ⟨4357, 4373, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_207 :
    m9t06_06bbb_odBoxOk 3
      ⟨4373, 4389, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_208 :
    m9t06_06bbb_odBoxOk 3
      ⟨4389, 4405, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_209 :
    m9t06_06bbb_odBoxOk 3
      ⟨4405, 4421, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_210 :
    m9t06_06bbb_odBoxOk 3
      ⟨4421, 4437, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_211 :
    m9t06_06bbb_odBoxOk 3
      ⟨4437, 4453, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_212 :
    m9t06_06bbb_odBoxOk 3
      ⟨4453, 4469, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_213 :
    m9t06_06bbb_odBoxOk 3
      ⟨4469, 4485, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_214 :
    m9t06_06bbb_odBoxOk 3
      ⟨4485, 4501, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_215 :
    m9t06_06bbb_odBoxOk 3
      ⟨4501, 4517, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_216 :
    m9t06_06bbb_odBoxOk 3
      ⟨4517, 4533, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_217 :
    m9t06_06bbb_odBoxOk 3
      ⟨4533, 4549, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_218 :
    m9t06_06bbb_odBoxOk 3
      ⟨4549, 4565, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_219 :
    m9t06_06bbb_odBoxOk 3
      ⟨4565, 4581, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_220 :
    m9t06_06bbb_odBoxOk 3
      ⟨4581, 4597, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_221 :
    m9t06_06bbb_odBoxOk 3
      ⟨4597, 4613, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_222 :
    m9t06_06bbb_odBoxOk 3
      ⟨4613, 4629, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_223 :
    m9t06_06bbb_odBoxOk 3
      ⟨4629, 4645, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_224 :
    m9t06_06bbb_odBoxOk 3
      ⟨4645, 4661, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_225 :
    m9t06_06bbb_odBoxOk 3
      ⟨4661, 4693, 512, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_226 :
    m9t06_06bbb_odBoxOk 3
      ⟨4693, 4725, 512, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_227 :
    m9t06_06bbb_odBoxOk 3
      ⟨4725, 4757, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_228 :
    m9t06_06bbb_odBoxOk 3
      ⟨4757, 4789, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_229 :
    m9t06_06bbb_odBoxOk 3
      ⟨4789, 4821, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_230 :
    m9t06_06bbb_odBoxOk 3
      ⟨4821, 4853, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_231 :
    m9t06_06bbb_odBoxOk 3
      ⟨4853, 4885, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_232 :
    m9t06_06bbb_odBoxOk 3
      ⟨4885, 4917, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_233 :
    m9t06_06bbb_odBoxOk 3
      ⟨4917, 4949, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_234 :
    m9t06_06bbb_odBoxOk 3
      ⟨4949, 4981, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_235 :
    m9t06_06bbb_odBoxOk 3
      ⟨4981, 5013, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_236 :
    m9t06_06bbb_odBoxOk 3
      ⟨5013, 5045, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_237 :
    m9t06_06bbb_odBoxOk 3
      ⟨5045, 5077, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_238 :
    m9t06_06bbb_odBoxOk 3
      ⟨5077, 5109, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_239 :
    m9t06_06bbb_odBoxOk 3
      ⟨5109, 5141, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_240 :
    m9t06_06bbb_odBoxOk 3
      ⟨5141, 5173, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_241 :
    m9t06_06bbb_odBoxOk 3
      ⟨5173, 5205, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_242 :
    m9t06_06bbb_odBoxOk 3
      ⟨5205, 5237, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_243 :
    m9t06_06bbb_odBoxOk 3
      ⟨5237, 5269, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_244 :
    m9t06_06bbb_odBoxOk 3
      ⟨5269, 5333, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_245 :
    m9t06_06bbb_odBoxOk 3
      ⟨5333, 5397, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_246 :
    m9t06_06bbb_odBoxOk 3
      ⟨5397, 5461, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_247 :
    m9t06_06bbb_odBoxOk 3
      ⟨5461, 5525, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_248 :
    m9t06_06bbb_odBoxOk 3
      ⟨5525, 5589, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_249 :
    m9t06_06bbb_odBoxOk 3
      ⟨5589, 5653, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_250 :
    m9t06_06bbb_odBoxOk 3
      ⟨5653, 5717, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_251 :
    m9t06_06bbb_odBoxOk 3
      ⟨5717, 5781, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_252 :
    m9t06_06bbb_odBoxOk 3
      ⟨5781, 5845, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_253 :
    m9t06_06bbb_odBoxOk 3
      ⟨5845, 5909, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_254 :
    m9t06_06bbb_odBoxOk 3
      ⟨5909, 5973, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_255 :
    m9t06_06bbb_odBoxOk 3
      ⟨5973, 6037, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_256 :
    m9t06_06bbb_odBoxOk 3
      ⟨6037, 6101, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_257 :
    m9t06_06bbb_odBoxOk 3
      ⟨6101, 6165, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_258 :
    m9t06_06bbb_odBoxOk 3
      ⟨6165, 6229, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_259 :
    m9t06_06bbb_odBoxOk 3
      ⟨6229, 6293, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_260 :
    m9t06_06bbb_odBoxOk 3
      ⟨6293, 6421, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_261 :
    m9t06_06bbb_odBoxOk 3
      ⟨6421, 6549, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_262 :
    m9t06_06bbb_odBoxOk 3
      ⟨6549, 6677, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_263 :
    m9t06_06bbb_odBoxOk 3
      ⟨6677, 6805, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_264 :
    m9t06_06bbb_odBoxOk 3
      ⟨6805, 6933, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_265 :
    m9t06_06bbb_odBoxOk 3
      ⟨6933, 7061, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_266 :
    m9t06_06bbb_odBoxOk 3
      ⟨7061, 7189, 512, 35, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_267 :
    m9t06_06bbb_odBoxOk 3
      ⟨7189, 7317, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_268 :
    m9t06_06bbb_odBoxOk 3
      ⟨7317, 7445, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_269 :
    m9t06_06bbb_odBoxOk 3
      ⟨7445, 7573, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_270 :
    m9t06_06bbb_odBoxOk 3
      ⟨7573, 7701, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_271 :
    m9t06_06bbb_odBoxOk 3
      ⟨7701, 7829, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_272 :
    m9t06_06bbb_odBoxOk 3
      ⟨7829, 7957, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_273 :
    m9t06_06bbb_odBoxOk 3
      ⟨7957, 8085, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_274 :
    m9t06_06bbb_odBoxOk 3
      ⟨8085, 8341, 512, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_275 :
    m9t06_06bbb_odBoxOk 3
      ⟨8341, 8597, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_276 :
    m9t06_06bbb_odBoxOk 3
      ⟨8597, 8853, 512, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_277 :
    m9t06_06bbb_odBoxOk 3
      ⟨8853, 9109, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_278 :
    m9t06_06bbb_odBoxOk 3
      ⟨9109, 9365, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_279 :
    m9t06_06bbb_odBoxOk 3
      ⟨9365, 9621, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_280 :
    m9t06_06bbb_odBoxOk 3
      ⟨9621, 9877, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_281 :
    m9t06_06bbb_odBoxOk 3
      ⟨9877, 10133, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_282 :
    m9t06_06bbb_odBoxOk 3
      ⟨10133, 10389, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_283 :
    m9t06_06bbb_odBoxOk 3
      ⟨10389, 10645, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_284 :
    m9t06_06bbb_odBoxOk 3
      ⟨10645, 10901, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_285 :
    m9t06_06bbb_odBoxOk 3
      ⟨10901, 11157, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_286 :
    m9t06_06bbb_odBoxOk 3
      ⟨11157, 11413, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_287 :
    m9t06_06bbb_odBoxOk 3
      ⟨11413, 11669, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_288 :
    m9t06_06bbb_odBoxOk 3
      ⟨11669, 12181, 512, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_289 :
    m9t06_06bbb_odBoxOk 3
      ⟨12181, 12693, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_290 :
    m9t06_06bbb_odBoxOk 3
      ⟨12693, 13205, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_291 :
    m9t06_06bbb_odBoxOk 3
      ⟨13205, 13717, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_292 :
    m9t06_06bbb_odBoxOk 3
      ⟨13717, 14229, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_293 :
    m9t06_06bbb_odBoxOk 3
      ⟨14229, 14741, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_294 :
    m9t06_06bbb_odBoxOk 3
      ⟨14741, 15253, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_295 :
    m9t06_06bbb_odBoxOk 3
      ⟨15253, 15765, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_296 :
    m9t06_06bbb_odBoxOk 3
      ⟨15765, 16277, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_297 :
    m9t06_06bbb_odBoxOk 3
      ⟨16277, 16789, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_298 :
    m9t06_06bbb_odBoxOk 3
      ⟨16789, 17301, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_299 :
    m9t06_06bbb_odBoxOk 3
      ⟨17301, 17813, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_300 :
    m9t06_06bbb_odBoxOk 3
      ⟨17813, 18325, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_301 :
    m9t06_06bbb_odBoxOk 3
      ⟨18325, 19349, 512, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_302 :
    m9t06_06bbb_odBoxOk 3
      ⟨19349, 20373, 512, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_303 :
    m9t06_06bbb_odBoxOk 3
      ⟨20373, 21397, 512, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_304 :
    m9t06_06bbb_odBoxOk 3
      ⟨21397, 22421, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_305 :
    m9t06_06bbb_odBoxOk 3
      ⟨22421, 23445, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_306 :
    m9t06_06bbb_odBoxOk 3
      ⟨23445, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bbb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bbb_pPos m9t06_06bbb_pNeg m9t06_06bbb_pPosCol m9t06_06bbb_pNegCol
      2067 2068 5581 5582 4000 3
      48 1
      2391 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bbb_pPos m9t06_06bbb_pNeg m9t06_06bbb_pPosCol m9t06_06bbb_pNegCol
      2067 2068 5581 5582 4000 3
      48 1
      4 1 (m9t06_06bbb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_59 <|
  hr
private theorem m9t06_06bbb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bbb_pPos m9t06_06bbb_pNeg m9t06_06bbb_pPosCol m9t06_06bbb_pNegCol
      2067 2068 5581 5582 4000 3
      48 1
      2981 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bbb_pPos m9t06_06bbb_pNeg m9t06_06bbb_pPosCol m9t06_06bbb_pNegCol
      2067 2068 5581 5582 4000 3
      48 1
      2391 512 (m9t06_06bbb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_119 <|
  hr
private theorem m9t06_06bbb_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bbb_pPos m9t06_06bbb_pNeg m9t06_06bbb_pPosCol m9t06_06bbb_pNegCol
      2067 2068 5581 5582 4000 3
      48 1
      3941 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bbb_pPos m9t06_06bbb_pNeg m9t06_06bbb_pPosCol m9t06_06bbb_pNegCol
      2067 2068 5581 5582 4000 3
      48 1
      2981 512 (m9t06_06bbb_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_179 <|
  hr
private theorem m9t06_06bbb_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bbb_pPos m9t06_06bbb_pNeg m9t06_06bbb_pPosCol m9t06_06bbb_pNegCol
      2067 2068 5581 5582 4000 3
      48 1
      5141 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bbb_pPos m9t06_06bbb_pNeg m9t06_06bbb_pPosCol m9t06_06bbb_pNegCol
      2067 2068 5581 5582 4000 3
      48 1
      3941 512 (m9t06_06bbb_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_239 <|
  hr
private theorem m9t06_06bbb_od3_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bbb_pPos m9t06_06bbb_pNeg m9t06_06bbb_pPosCol m9t06_06bbb_pNegCol
      2067 2068 5581 5582 4000 3
      48 1
      17813 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bbb_pPos m9t06_06bbb_pNeg m9t06_06bbb_pPosCol m9t06_06bbb_pNegCol
      2067 2068 5581 5582 4000 3
      48 1
      5141 512 (m9t06_06bbb_od3_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_299 <|
  hr
private theorem m9t06_06bbb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bbb_pPos m9t06_06bbb_pNeg m9t06_06bbb_pPosCol m9t06_06bbb_pNegCol
      2067 2068 5581 5582 4000 3
      48 1
      17813 512 m9t06_06bbb_od3_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bbb_od3_306 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06_06bbb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bbb_pPos m9t06_06bbb_pNeg m9t06_06bbb_pPosCol m9t06_06bbb_pNegCol
      2067 2068 5581 5582 4000 3
      48 1
      4 1 m9t06_06bbb_od3_boxes = true :=
  m9t06_06bbb_od3_ok_s0 <|
  m9t06_06bbb_od3_ok_s1 <|
  m9t06_06bbb_od3_ok_s2 <|
  m9t06_06bbb_od3_ok_s3 <|
  m9t06_06bbb_od3_ok_s4 <|
  m9t06_06bbb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
