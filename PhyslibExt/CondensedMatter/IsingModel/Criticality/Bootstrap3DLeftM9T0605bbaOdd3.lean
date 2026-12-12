/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0605bbaCore

/-!
# Mixed Odd Chunk 3 for `[0.51675,0.517]x[1.3945,1.39475]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t06_05bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06_05bba_od3_0 :
    m9t06_05bba_odBoxOk 3
      ⟨512, 513, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_1 :
    m9t06_05bba_odBoxOk 3
      ⟨513, 515, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_2 :
    m9t06_05bba_odBoxOk 3
      ⟨515, 519, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_3 :
    m9t06_05bba_odBoxOk 3
      ⟨519, 523, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_4 :
    m9t06_05bba_odBoxOk 3
      ⟨523, 527, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_5 :
    m9t06_05bba_odBoxOk 3
      ⟨527, 531, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_6 :
    m9t06_05bba_odBoxOk 3
      ⟨531, 535, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_7 :
    m9t06_05bba_odBoxOk 3
      ⟨535, 539, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_8 :
    m9t06_05bba_odBoxOk 3
      ⟨539, 543, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_9 :
    m9t06_05bba_odBoxOk 3
      ⟨543, 547, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_10 :
    m9t06_05bba_odBoxOk 3
      ⟨547, 551, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_11 :
    m9t06_05bba_odBoxOk 3
      ⟨551, 555, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_12 :
    m9t06_05bba_odBoxOk 3
      ⟨555, 559, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_13 :
    m9t06_05bba_odBoxOk 3
      ⟨559, 563, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_14 :
    m9t06_05bba_odBoxOk 3
      ⟨563, 565, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_15 :
    m9t06_05bba_odBoxOk 3
      ⟨565, 567, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_16 :
    m9t06_05bba_odBoxOk 3
      ⟨567, 569, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_17 :
    m9t06_05bba_odBoxOk 3
      ⟨569, 571, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_18 :
    m9t06_05bba_odBoxOk 3
      ⟨571, 573, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_19 :
    m9t06_05bba_odBoxOk 3
      ⟨573, 575, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_20 :
    m9t06_05bba_odBoxOk 3
      ⟨575, 577, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_21 :
    m9t06_05bba_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_22 :
    m9t06_05bba_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_23 :
    m9t06_05bba_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_24 :
    m9t06_05bba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_25 :
    m9t06_05bba_odBoxOk 3
      ⟨581, 582, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_26 :
    m9t06_05bba_odBoxOk 3
      ⟨582, 583, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_27 :
    m9t06_05bba_odBoxOk 3
      ⟨583, 584, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_28 :
    m9t06_05bba_odBoxOk 3
      ⟨584, 585, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_29 :
    m9t06_05bba_odBoxOk 3
      ⟨1170, 1171, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_30 :
    m9t06_05bba_odBoxOk 3
      ⟨1171, 1172, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_31 :
    m9t06_05bba_odBoxOk 3
      ⟨1172, 1173, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_32 :
    m9t06_05bba_odBoxOk 3
      ⟨1173, 1174, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_33 :
    m9t06_05bba_odBoxOk 3
      ⟨1174, 1175, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_34 :
    m9t06_05bba_odBoxOk 3
      ⟨1175, 1176, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_35 :
    m9t06_05bba_odBoxOk 3
      ⟨1176, 1177, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_36 :
    m9t06_05bba_odBoxOk 3
      ⟨1177, 1178, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_37 :
    m9t06_05bba_odBoxOk 3
      ⟨1178, 1179, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_38 :
    m9t06_05bba_odBoxOk 3
      ⟨1179, 1180, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_39 :
    m9t06_05bba_odBoxOk 3
      ⟨1180, 1181, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_40 :
    m9t06_05bba_odBoxOk 3
      ⟨1181, 1182, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_41 :
    m9t06_05bba_odBoxOk 3
      ⟨2364, 2365, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_42 :
    m9t06_05bba_odBoxOk 3
      ⟨2365, 2366, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_43 :
    m9t06_05bba_odBoxOk 3
      ⟨2366, 2367, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_44 :
    m9t06_05bba_odBoxOk 3
      ⟨2367, 2368, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_45 :
    m9t06_05bba_odBoxOk 3
      ⟨2368, 2369, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_46 :
    m9t06_05bba_odBoxOk 3
      ⟨2369, 2370, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_47 :
    m9t06_05bba_odBoxOk 3
      ⟨2370, 2371, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_48 :
    m9t06_05bba_odBoxOk 3
      ⟨2371, 2372, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_49 :
    m9t06_05bba_odBoxOk 3
      ⟨4744, 4745, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_50 :
    m9t06_05bba_odBoxOk 3
      ⟨4745, 4746, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_51 :
    m9t06_05bba_odBoxOk 3
      ⟨4746, 4747, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_52 :
    m9t06_05bba_odBoxOk 3
      ⟨4747, 4748, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_53 :
    m9t06_05bba_odBoxOk 3
      ⟨4748, 4749, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_54 :
    m9t06_05bba_odBoxOk 3
      ⟨4749, 4750, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_55 :
    m9t06_05bba_odBoxOk 3
      ⟨4750, 4751, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_56 :
    m9t06_05bba_odBoxOk 3
      ⟨4751, 4752, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_57 :
    m9t06_05bba_odBoxOk 3
      ⟨4752, 4753, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_58 :
    m9t06_05bba_odBoxOk 3
      ⟨4753, 4754, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_59 :
    m9t06_05bba_odBoxOk 3
      ⟨2377, 2378, 512, 50, 20, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_60 :
    m9t06_05bba_odBoxOk 3
      ⟨2378, 2379, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_61 :
    m9t06_05bba_odBoxOk 3
      ⟨2379, 2380, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_62 :
    m9t06_05bba_odBoxOk 3
      ⟨2380, 2381, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_63 :
    m9t06_05bba_odBoxOk 3
      ⟨2381, 2382, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_64 :
    m9t06_05bba_odBoxOk 3
      ⟨2382, 2383, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_65 :
    m9t06_05bba_odBoxOk 3
      ⟨2383, 2384, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_66 :
    m9t06_05bba_odBoxOk 3
      ⟨2384, 2385, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_67 :
    m9t06_05bba_odBoxOk 3
      ⟨2385, 2387, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_68 :
    m9t06_05bba_odBoxOk 3
      ⟨2387, 2389, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_69 :
    m9t06_05bba_odBoxOk 3
      ⟨2389, 2391, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_70 :
    m9t06_05bba_odBoxOk 3
      ⟨2391, 2393, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_71 :
    m9t06_05bba_odBoxOk 3
      ⟨2393, 2395, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_72 :
    m9t06_05bba_odBoxOk 3
      ⟨2395, 2397, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_73 :
    m9t06_05bba_odBoxOk 3
      ⟨2397, 2399, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_74 :
    m9t06_05bba_odBoxOk 3
      ⟨2399, 2401, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_75 :
    m9t06_05bba_odBoxOk 3
      ⟨2401, 2403, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_76 :
    m9t06_05bba_odBoxOk 3
      ⟨2403, 2407, 512, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_77 :
    m9t06_05bba_odBoxOk 3
      ⟨2407, 2411, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_78 :
    m9t06_05bba_odBoxOk 3
      ⟨2411, 2415, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_79 :
    m9t06_05bba_odBoxOk 3
      ⟨2415, 2419, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_80 :
    m9t06_05bba_odBoxOk 3
      ⟨2419, 2423, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_81 :
    m9t06_05bba_odBoxOk 3
      ⟨2423, 2427, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_82 :
    m9t06_05bba_odBoxOk 3
      ⟨2427, 2431, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_83 :
    m9t06_05bba_odBoxOk 3
      ⟨2431, 2435, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_84 :
    m9t06_05bba_odBoxOk 3
      ⟨2435, 2439, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_85 :
    m9t06_05bba_odBoxOk 3
      ⟨2439, 2443, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_86 :
    m9t06_05bba_odBoxOk 3
      ⟨2443, 2447, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_87 :
    m9t06_05bba_odBoxOk 3
      ⟨2447, 2451, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_88 :
    m9t06_05bba_odBoxOk 3
      ⟨2451, 2459, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_89 :
    m9t06_05bba_odBoxOk 3
      ⟨2459, 2467, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_90 :
    m9t06_05bba_odBoxOk 3
      ⟨2467, 2475, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_91 :
    m9t06_05bba_odBoxOk 3
      ⟨2475, 2483, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_92 :
    m9t06_05bba_odBoxOk 3
      ⟨2483, 2491, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_93 :
    m9t06_05bba_odBoxOk 3
      ⟨2491, 2499, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_94 :
    m9t06_05bba_odBoxOk 3
      ⟨2499, 2507, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_95 :
    m9t06_05bba_odBoxOk 3
      ⟨2507, 2515, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_96 :
    m9t06_05bba_odBoxOk 3
      ⟨2515, 2523, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_97 :
    m9t06_05bba_odBoxOk 3
      ⟨2523, 2531, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_98 :
    m9t06_05bba_odBoxOk 3
      ⟨2531, 2539, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_99 :
    m9t06_05bba_odBoxOk 3
      ⟨2539, 2547, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_100 :
    m9t06_05bba_odBoxOk 3
      ⟨2547, 2555, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_101 :
    m9t06_05bba_odBoxOk 3
      ⟨2555, 2563, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_102 :
    m9t06_05bba_odBoxOk 3
      ⟨2563, 2571, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_103 :
    m9t06_05bba_odBoxOk 3
      ⟨2571, 2579, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_104 :
    m9t06_05bba_odBoxOk 3
      ⟨2579, 2595, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_105 :
    m9t06_05bba_odBoxOk 3
      ⟨2595, 2611, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_106 :
    m9t06_05bba_odBoxOk 3
      ⟨2611, 2627, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_107 :
    m9t06_05bba_odBoxOk 3
      ⟨2627, 2643, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_108 :
    m9t06_05bba_odBoxOk 3
      ⟨2643, 2659, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_109 :
    m9t06_05bba_odBoxOk 3
      ⟨2659, 2675, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_110 :
    m9t06_05bba_odBoxOk 3
      ⟨2675, 2691, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_111 :
    m9t06_05bba_odBoxOk 3
      ⟨2691, 2707, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_112 :
    m9t06_05bba_odBoxOk 3
      ⟨2707, 2723, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_113 :
    m9t06_05bba_odBoxOk 3
      ⟨2723, 2739, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_114 :
    m9t06_05bba_odBoxOk 3
      ⟨2739, 2755, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_115 :
    m9t06_05bba_odBoxOk 3
      ⟨2755, 2771, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_116 :
    m9t06_05bba_odBoxOk 3
      ⟨2771, 2787, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_117 :
    m9t06_05bba_odBoxOk 3
      ⟨2787, 2803, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_118 :
    m9t06_05bba_odBoxOk 3
      ⟨2803, 2819, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_119 :
    m9t06_05bba_odBoxOk 3
      ⟨2819, 2835, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_120 :
    m9t06_05bba_odBoxOk 3
      ⟨2835, 2851, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_121 :
    m9t06_05bba_odBoxOk 3
      ⟨2851, 2867, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_122 :
    m9t06_05bba_odBoxOk 3
      ⟨2867, 2883, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_123 :
    m9t06_05bba_odBoxOk 3
      ⟨2883, 2899, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_124 :
    m9t06_05bba_odBoxOk 3
      ⟨2899, 2915, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_125 :
    m9t06_05bba_odBoxOk 3
      ⟨2915, 2931, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_126 :
    m9t06_05bba_odBoxOk 3
      ⟨2931, 2947, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_127 :
    m9t06_05bba_odBoxOk 3
      ⟨2947, 2963, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_128 :
    m9t06_05bba_odBoxOk 3
      ⟨2963, 2979, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_129 :
    m9t06_05bba_odBoxOk 3
      ⟨2979, 2995, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_130 :
    m9t06_05bba_odBoxOk 3
      ⟨2995, 3011, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_131 :
    m9t06_05bba_odBoxOk 3
      ⟨3011, 3027, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_132 :
    m9t06_05bba_odBoxOk 3
      ⟨3027, 3043, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_133 :
    m9t06_05bba_odBoxOk 3
      ⟨3043, 3059, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_134 :
    m9t06_05bba_odBoxOk 3
      ⟨3059, 3075, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_135 :
    m9t06_05bba_odBoxOk 3
      ⟨3075, 3091, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_136 :
    m9t06_05bba_odBoxOk 3
      ⟨3091, 3107, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_137 :
    m9t06_05bba_odBoxOk 3
      ⟨3107, 3123, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_138 :
    m9t06_05bba_odBoxOk 3
      ⟨3123, 3139, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_139 :
    m9t06_05bba_odBoxOk 3
      ⟨3139, 3155, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_140 :
    m9t06_05bba_odBoxOk 3
      ⟨3155, 3171, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_141 :
    m9t06_05bba_odBoxOk 3
      ⟨3171, 3187, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_142 :
    m9t06_05bba_odBoxOk 3
      ⟨3187, 3203, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_143 :
    m9t06_05bba_odBoxOk 3
      ⟨3203, 3219, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_144 :
    m9t06_05bba_odBoxOk 3
      ⟨3219, 3235, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_145 :
    m9t06_05bba_odBoxOk 3
      ⟨3235, 3251, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_146 :
    m9t06_05bba_odBoxOk 3
      ⟨3251, 3267, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_147 :
    m9t06_05bba_odBoxOk 3
      ⟨3267, 3283, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_148 :
    m9t06_05bba_odBoxOk 3
      ⟨3283, 3299, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_149 :
    m9t06_05bba_odBoxOk 3
      ⟨3299, 3315, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_150 :
    m9t06_05bba_odBoxOk 3
      ⟨3315, 3331, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_151 :
    m9t06_05bba_odBoxOk 3
      ⟨3331, 3347, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_152 :
    m9t06_05bba_odBoxOk 3
      ⟨3347, 3363, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_153 :
    m9t06_05bba_odBoxOk 3
      ⟨3363, 3379, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_154 :
    m9t06_05bba_odBoxOk 3
      ⟨3379, 3395, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_155 :
    m9t06_05bba_odBoxOk 3
      ⟨3395, 3411, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_156 :
    m9t06_05bba_odBoxOk 3
      ⟨3411, 3427, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_157 :
    m9t06_05bba_odBoxOk 3
      ⟨3427, 3443, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_158 :
    m9t06_05bba_odBoxOk 3
      ⟨3443, 3459, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_159 :
    m9t06_05bba_odBoxOk 3
      ⟨3459, 3475, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_160 :
    m9t06_05bba_odBoxOk 3
      ⟨3475, 3491, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_161 :
    m9t06_05bba_odBoxOk 3
      ⟨3491, 3507, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_162 :
    m9t06_05bba_odBoxOk 3
      ⟨3507, 3523, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_163 :
    m9t06_05bba_odBoxOk 3
      ⟨3523, 3539, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_164 :
    m9t06_05bba_odBoxOk 3
      ⟨3539, 3555, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_165 :
    m9t06_05bba_odBoxOk 3
      ⟨3555, 3571, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_166 :
    m9t06_05bba_odBoxOk 3
      ⟨3571, 3587, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_167 :
    m9t06_05bba_odBoxOk 3
      ⟨3587, 3603, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_168 :
    m9t06_05bba_odBoxOk 3
      ⟨3603, 3619, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_169 :
    m9t06_05bba_odBoxOk 3
      ⟨3619, 3635, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_170 :
    m9t06_05bba_odBoxOk 3
      ⟨3635, 3651, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_171 :
    m9t06_05bba_odBoxOk 3
      ⟨3651, 3667, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_172 :
    m9t06_05bba_odBoxOk 3
      ⟨3667, 3683, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_173 :
    m9t06_05bba_odBoxOk 3
      ⟨3683, 3699, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_174 :
    m9t06_05bba_odBoxOk 3
      ⟨3699, 3715, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_175 :
    m9t06_05bba_odBoxOk 3
      ⟨3715, 3731, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_176 :
    m9t06_05bba_odBoxOk 3
      ⟨3731, 3747, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_177 :
    m9t06_05bba_odBoxOk 3
      ⟨3747, 3763, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_178 :
    m9t06_05bba_odBoxOk 3
      ⟨3763, 3779, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_179 :
    m9t06_05bba_odBoxOk 3
      ⟨3779, 3795, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_180 :
    m9t06_05bba_odBoxOk 3
      ⟨3795, 3811, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_181 :
    m9t06_05bba_odBoxOk 3
      ⟨3811, 3827, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_182 :
    m9t06_05bba_odBoxOk 3
      ⟨3827, 3843, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_183 :
    m9t06_05bba_odBoxOk 3
      ⟨3843, 3859, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_184 :
    m9t06_05bba_odBoxOk 3
      ⟨3859, 3875, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_185 :
    m9t06_05bba_odBoxOk 3
      ⟨3875, 3891, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_186 :
    m9t06_05bba_odBoxOk 3
      ⟨3891, 3907, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_187 :
    m9t06_05bba_odBoxOk 3
      ⟨3907, 3923, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_188 :
    m9t06_05bba_odBoxOk 3
      ⟨3923, 3939, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_189 :
    m9t06_05bba_odBoxOk 3
      ⟨3939, 3955, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_190 :
    m9t06_05bba_odBoxOk 3
      ⟨3955, 3971, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_191 :
    m9t06_05bba_odBoxOk 3
      ⟨3971, 3987, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_192 :
    m9t06_05bba_odBoxOk 3
      ⟨3987, 4003, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_193 :
    m9t06_05bba_odBoxOk 3
      ⟨4003, 4019, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_194 :
    m9t06_05bba_odBoxOk 3
      ⟨4019, 4035, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_195 :
    m9t06_05bba_odBoxOk 3
      ⟨4035, 4051, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_196 :
    m9t06_05bba_odBoxOk 3
      ⟨4051, 4067, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_197 :
    m9t06_05bba_odBoxOk 3
      ⟨4067, 4083, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_198 :
    m9t06_05bba_odBoxOk 3
      ⟨4083, 4099, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_199 :
    m9t06_05bba_odBoxOk 3
      ⟨4099, 4115, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_200 :
    m9t06_05bba_odBoxOk 3
      ⟨4115, 4131, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_201 :
    m9t06_05bba_odBoxOk 3
      ⟨4131, 4147, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_202 :
    m9t06_05bba_odBoxOk 3
      ⟨4147, 4163, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_203 :
    m9t06_05bba_odBoxOk 3
      ⟨4163, 4179, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_204 :
    m9t06_05bba_odBoxOk 3
      ⟨4179, 4195, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_205 :
    m9t06_05bba_odBoxOk 3
      ⟨4195, 4211, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_206 :
    m9t06_05bba_odBoxOk 3
      ⟨4211, 4227, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_207 :
    m9t06_05bba_odBoxOk 3
      ⟨4227, 4243, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_208 :
    m9t06_05bba_odBoxOk 3
      ⟨4243, 4259, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_209 :
    m9t06_05bba_odBoxOk 3
      ⟨4259, 4275, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_210 :
    m9t06_05bba_odBoxOk 3
      ⟨4275, 4291, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_211 :
    m9t06_05bba_odBoxOk 3
      ⟨4291, 4307, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_212 :
    m9t06_05bba_odBoxOk 3
      ⟨4307, 4323, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_213 :
    m9t06_05bba_odBoxOk 3
      ⟨4323, 4339, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_214 :
    m9t06_05bba_odBoxOk 3
      ⟨4339, 4355, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_215 :
    m9t06_05bba_odBoxOk 3
      ⟨4355, 4371, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_216 :
    m9t06_05bba_odBoxOk 3
      ⟨4371, 4387, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_217 :
    m9t06_05bba_odBoxOk 3
      ⟨4387, 4403, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_218 :
    m9t06_05bba_odBoxOk 3
      ⟨4403, 4419, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_219 :
    m9t06_05bba_odBoxOk 3
      ⟨4419, 4435, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_220 :
    m9t06_05bba_odBoxOk 3
      ⟨4435, 4451, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_221 :
    m9t06_05bba_odBoxOk 3
      ⟨4451, 4467, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_222 :
    m9t06_05bba_odBoxOk 3
      ⟨4467, 4483, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_223 :
    m9t06_05bba_odBoxOk 3
      ⟨4483, 4499, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_224 :
    m9t06_05bba_odBoxOk 3
      ⟨4499, 4515, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_225 :
    m9t06_05bba_odBoxOk 3
      ⟨4515, 4531, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_226 :
    m9t06_05bba_odBoxOk 3
      ⟨4531, 4547, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_227 :
    m9t06_05bba_odBoxOk 3
      ⟨4547, 4563, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_228 :
    m9t06_05bba_odBoxOk 3
      ⟨4563, 4579, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_229 :
    m9t06_05bba_odBoxOk 3
      ⟨4579, 4595, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_230 :
    m9t06_05bba_odBoxOk 3
      ⟨4595, 4611, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_231 :
    m9t06_05bba_odBoxOk 3
      ⟨4611, 4627, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_232 :
    m9t06_05bba_odBoxOk 3
      ⟨4627, 4643, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_233 :
    m9t06_05bba_odBoxOk 3
      ⟨4643, 4659, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_234 :
    m9t06_05bba_odBoxOk 3
      ⟨4659, 4691, 512, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_235 :
    m9t06_05bba_odBoxOk 3
      ⟨4691, 4723, 512, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_236 :
    m9t06_05bba_odBoxOk 3
      ⟨4723, 4755, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_237 :
    m9t06_05bba_odBoxOk 3
      ⟨4755, 4787, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_238 :
    m9t06_05bba_odBoxOk 3
      ⟨4787, 4819, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_239 :
    m9t06_05bba_odBoxOk 3
      ⟨4819, 4851, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_240 :
    m9t06_05bba_odBoxOk 3
      ⟨4851, 4883, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_241 :
    m9t06_05bba_odBoxOk 3
      ⟨4883, 4915, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_242 :
    m9t06_05bba_odBoxOk 3
      ⟨4915, 4947, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_243 :
    m9t06_05bba_odBoxOk 3
      ⟨4947, 4979, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_244 :
    m9t06_05bba_odBoxOk 3
      ⟨4979, 5011, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_245 :
    m9t06_05bba_odBoxOk 3
      ⟨5011, 5043, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_246 :
    m9t06_05bba_odBoxOk 3
      ⟨5043, 5075, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_247 :
    m9t06_05bba_odBoxOk 3
      ⟨5075, 5107, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_248 :
    m9t06_05bba_odBoxOk 3
      ⟨5107, 5139, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_249 :
    m9t06_05bba_odBoxOk 3
      ⟨5139, 5171, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_250 :
    m9t06_05bba_odBoxOk 3
      ⟨5171, 5203, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_251 :
    m9t06_05bba_odBoxOk 3
      ⟨5203, 5235, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_252 :
    m9t06_05bba_odBoxOk 3
      ⟨5235, 5267, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_253 :
    m9t06_05bba_odBoxOk 3
      ⟨5267, 5331, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_254 :
    m9t06_05bba_odBoxOk 3
      ⟨5331, 5395, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_255 :
    m9t06_05bba_odBoxOk 3
      ⟨5395, 5459, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_256 :
    m9t06_05bba_odBoxOk 3
      ⟨5459, 5523, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_257 :
    m9t06_05bba_odBoxOk 3
      ⟨5523, 5587, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_258 :
    m9t06_05bba_odBoxOk 3
      ⟨5587, 5651, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_259 :
    m9t06_05bba_odBoxOk 3
      ⟨5651, 5715, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_260 :
    m9t06_05bba_odBoxOk 3
      ⟨5715, 5779, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_261 :
    m9t06_05bba_odBoxOk 3
      ⟨5779, 5843, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_262 :
    m9t06_05bba_odBoxOk 3
      ⟨5843, 5907, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_263 :
    m9t06_05bba_odBoxOk 3
      ⟨5907, 5971, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_264 :
    m9t06_05bba_odBoxOk 3
      ⟨5971, 6035, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_265 :
    m9t06_05bba_odBoxOk 3
      ⟨6035, 6099, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_266 :
    m9t06_05bba_odBoxOk 3
      ⟨6099, 6163, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_267 :
    m9t06_05bba_odBoxOk 3
      ⟨6163, 6227, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_268 :
    m9t06_05bba_odBoxOk 3
      ⟨6227, 6291, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_269 :
    m9t06_05bba_odBoxOk 3
      ⟨6291, 6419, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_270 :
    m9t06_05bba_odBoxOk 3
      ⟨6419, 6547, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_271 :
    m9t06_05bba_odBoxOk 3
      ⟨6547, 6675, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_272 :
    m9t06_05bba_odBoxOk 3
      ⟨6675, 6803, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_273 :
    m9t06_05bba_odBoxOk 3
      ⟨6803, 6931, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_274 :
    m9t06_05bba_odBoxOk 3
      ⟨6931, 7059, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_275 :
    m9t06_05bba_odBoxOk 3
      ⟨7059, 7187, 512, 35, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_276 :
    m9t06_05bba_odBoxOk 3
      ⟨7187, 7315, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_277 :
    m9t06_05bba_odBoxOk 3
      ⟨7315, 7443, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_278 :
    m9t06_05bba_odBoxOk 3
      ⟨7443, 7571, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_279 :
    m9t06_05bba_odBoxOk 3
      ⟨7571, 7699, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_280 :
    m9t06_05bba_odBoxOk 3
      ⟨7699, 7827, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_281 :
    m9t06_05bba_odBoxOk 3
      ⟨7827, 7955, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_282 :
    m9t06_05bba_odBoxOk 3
      ⟨7955, 8083, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_283 :
    m9t06_05bba_odBoxOk 3
      ⟨8083, 8339, 512, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_284 :
    m9t06_05bba_odBoxOk 3
      ⟨8339, 8595, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_285 :
    m9t06_05bba_odBoxOk 3
      ⟨8595, 8851, 512, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_286 :
    m9t06_05bba_odBoxOk 3
      ⟨8851, 9107, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_287 :
    m9t06_05bba_odBoxOk 3
      ⟨9107, 9363, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_288 :
    m9t06_05bba_odBoxOk 3
      ⟨9363, 9619, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_289 :
    m9t06_05bba_odBoxOk 3
      ⟨9619, 9875, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_290 :
    m9t06_05bba_odBoxOk 3
      ⟨9875, 10131, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_291 :
    m9t06_05bba_odBoxOk 3
      ⟨10131, 10387, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_292 :
    m9t06_05bba_odBoxOk 3
      ⟨10387, 10643, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_293 :
    m9t06_05bba_odBoxOk 3
      ⟨10643, 10899, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_294 :
    m9t06_05bba_odBoxOk 3
      ⟨10899, 11155, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_295 :
    m9t06_05bba_odBoxOk 3
      ⟨11155, 11411, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_296 :
    m9t06_05bba_odBoxOk 3
      ⟨11411, 11667, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_297 :
    m9t06_05bba_odBoxOk 3
      ⟨11667, 12179, 512, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_298 :
    m9t06_05bba_odBoxOk 3
      ⟨12179, 12691, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_299 :
    m9t06_05bba_odBoxOk 3
      ⟨12691, 13203, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_300 :
    m9t06_05bba_odBoxOk 3
      ⟨13203, 13715, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_301 :
    m9t06_05bba_odBoxOk 3
      ⟨13715, 14227, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_302 :
    m9t06_05bba_odBoxOk 3
      ⟨14227, 14739, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_303 :
    m9t06_05bba_odBoxOk 3
      ⟨14739, 15251, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_304 :
    m9t06_05bba_odBoxOk 3
      ⟨15251, 15763, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_305 :
    m9t06_05bba_odBoxOk 3
      ⟨15763, 16275, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_306 :
    m9t06_05bba_odBoxOk 3
      ⟨16275, 16787, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_307 :
    m9t06_05bba_odBoxOk 3
      ⟨16787, 17299, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_308 :
    m9t06_05bba_odBoxOk 3
      ⟨17299, 17811, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_309 :
    m9t06_05bba_odBoxOk 3
      ⟨17811, 18323, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_310 :
    m9t06_05bba_odBoxOk 3
      ⟨18323, 19347, 512, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_311 :
    m9t06_05bba_odBoxOk 3
      ⟨19347, 20371, 512, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_312 :
    m9t06_05bba_odBoxOk 3
      ⟨20371, 21395, 512, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_313 :
    m9t06_05bba_odBoxOk 3
      ⟨21395, 22419, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_314 :
    m9t06_05bba_odBoxOk 3
      ⟨22419, 23443, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_315 :
    m9t06_05bba_odBoxOk 3
      ⟨23443, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 3
      48 1
      2378 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 3
      48 1
      4 1 (m9t06_05bba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_59 <|
  hr
private theorem m9t06_05bba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 3
      48 1
      2835 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 3
      48 1
      2378 512 (m9t06_05bba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_119 <|
  hr
private theorem m9t06_05bba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 3
      48 1
      3795 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 3
      48 1
      2835 512 (m9t06_05bba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_179 <|
  hr
private theorem m9t06_05bba_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 3
      48 1
      4851 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 3
      48 1
      3795 512 (m9t06_05bba_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_239 <|
  hr
private theorem m9t06_05bba_od3_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 3
      48 1
      13203 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 3
      48 1
      4851 512 (m9t06_05bba_od3_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_299 <|
  hr
private theorem m9t06_05bba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 3
      48 1
      13203 512 m9t06_05bba_od3_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od3_315 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06_05bba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 3
      48 1
      4 1 m9t06_05bba_od3_boxes = true :=
  m9t06_05bba_od3_ok_s0 <|
  m9t06_05bba_od3_ok_s1 <|
  m9t06_05bba_od3_ok_s2 <|
  m9t06_05bba_od3_ok_s3 <|
  m9t06_05bba_od3_ok_s4 <|
  m9t06_05bba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
