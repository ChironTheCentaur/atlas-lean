/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbbCore

/-!
# Mixed Odd Chunk 3 for `[0.516875,0.517]x[1.397375,1.3975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t07p_03bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_03bbbbb_od3_0 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_1 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_2 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_3 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨131, 133, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_4 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨133, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_5 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨135, 137, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_6 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_7 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_8 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_9 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_10 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_11 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_12 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨143, 144, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_13 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_14 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_15 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨580, 581, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_16 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_17 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_18 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_19 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_20 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_21 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_22 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_23 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨588, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_24 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨1178, 1179, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_25 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨1179, 1180, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_26 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_27 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨1181, 1182, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_28 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_29 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨1183, 1184, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_30 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2368, 2369, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_31 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2369, 2370, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_32 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2370, 2371, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_33 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2371, 2372, 512, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_34 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4744, 4745, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_35 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4745, 4746, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_36 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2373, 2374, 512, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_37 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2374, 2375, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_38 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2375, 2376, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_39 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2376, 2377, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_40 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2377, 2379, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_41 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2379, 2381, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_42 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2381, 2383, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_43 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2383, 2385, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_44 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2385, 2389, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_45 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2389, 2393, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_46 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2393, 2397, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_47 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2397, 2401, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_48 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2401, 2405, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_49 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2405, 2409, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_50 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2409, 2417, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_51 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2417, 2425, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_52 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2425, 2433, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_53 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2433, 2441, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_54 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2441, 2449, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_55 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2449, 2457, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_56 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2457, 2473, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_57 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2473, 2489, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_58 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2489, 2505, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_59 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2505, 2521, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_60 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2521, 2537, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_61 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2537, 2553, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_62 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2553, 2569, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_63 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2569, 2585, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_64 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2585, 2617, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_65 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2617, 2649, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_66 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2649, 2681, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_67 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2681, 2713, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_68 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2713, 2745, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_69 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2745, 2777, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_70 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2777, 2809, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_71 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2809, 2841, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_72 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2841, 2873, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_73 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2873, 2905, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_74 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2905, 2937, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_75 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨2937, 3001, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_76 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨3001, 3065, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_77 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨3065, 3129, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_78 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨3129, 3193, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_79 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨3193, 3257, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_80 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨3257, 3321, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_81 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨3321, 3385, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_82 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨3385, 3449, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_83 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨3449, 3513, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_84 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨3513, 3577, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_85 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨3577, 3641, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_86 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨3641, 3705, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_87 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨3705, 3769, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_88 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨3769, 3833, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_89 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨3833, 3897, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_90 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨3897, 3961, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_91 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨3961, 4025, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_92 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4025, 4089, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_93 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4089, 4153, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_94 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4153, 4217, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_95 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4217, 4249, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_96 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4249, 4281, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_97 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4281, 4313, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_98 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4313, 4345, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_99 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4345, 4377, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_100 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4377, 4409, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_101 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4409, 4441, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_102 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4441, 4473, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_103 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4473, 4505, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_104 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4505, 4537, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_105 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4537, 4569, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_106 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4569, 4601, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_107 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4601, 4633, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_108 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4633, 4649, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_109 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4649, 4665, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_110 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4665, 4681, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_111 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4681, 4697, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_112 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4697, 4713, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_113 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4713, 4729, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_114 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4729, 4745, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_115 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4745, 4761, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_116 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4761, 4777, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_117 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4777, 4793, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_118 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4793, 4809, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_119 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4809, 4825, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_120 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4825, 4841, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_121 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4841, 4857, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_122 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4857, 4873, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_123 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4873, 4889, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_124 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4889, 4905, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_125 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4905, 4921, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_126 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4921, 4953, 512, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_127 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4953, 4985, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_128 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨4985, 5017, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_129 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨5017, 5049, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_130 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨5049, 5081, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_131 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨5081, 5113, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_132 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨5113, 5145, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_133 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨5145, 5177, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_134 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨5177, 5209, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_135 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨5209, 5273, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_136 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨5273, 5337, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_137 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨5337, 5401, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_138 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨5401, 5465, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_139 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨5465, 5529, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_140 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨5529, 5593, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_141 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨5593, 5657, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_142 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨5657, 5721, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_143 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨5721, 5785, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_144 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨5785, 5849, 512, 37, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_145 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨5849, 5913, 512, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_146 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨5913, 6041, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_147 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨6041, 6169, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_148 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨6169, 6297, 512, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_149 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨6297, 6425, 512, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_150 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨6425, 6553, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_151 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨6553, 6681, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_152 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨6681, 6809, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_153 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨6809, 6937, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_154 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨6937, 7065, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_155 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨7065, 7193, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_156 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨7193, 7321, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_157 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨7321, 7449, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_158 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨7449, 7705, 512, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_159 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨7705, 7961, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_160 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨7961, 8217, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_161 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨8217, 8473, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_162 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨8473, 8729, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_163 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨8729, 8985, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_164 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨8985, 9241, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_165 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨9241, 9497, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_166 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨9497, 9753, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_167 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨9753, 10009, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_168 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨10009, 10265, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_169 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨10265, 10521, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_170 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨10521, 10777, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_171 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨10777, 11289, 512, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_172 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨11289, 11801, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_173 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨11801, 12313, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_174 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨12313, 12825, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_175 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨12825, 13337, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_176 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨13337, 13849, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_177 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨13849, 14361, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_178 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨14361, 14873, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_179 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨14873, 15385, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_180 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨15385, 15897, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_181 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨15897, 16409, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_182 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨16409, 16921, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_183 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨16921, 17433, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_184 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨17433, 17945, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_185 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨17945, 18969, 512, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_186 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨18969, 19993, 512, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_187 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨19993, 21017, 512, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_188 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨21017, 22041, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_189 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨22041, 23065, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_190 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨46130, 47641, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_191 :
    m9t07p_03bbbbb_odBoxOk 3
      ⟨47641, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 3
      48 1
      2521 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 3
      48 1
      4 1 (m9t07p_03bbbbb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_59 <|
  hr
private theorem m9t07p_03bbbbb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 3
      48 1
      4825 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 3
      48 1
      2521 512 (m9t07p_03bbbbb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_119 <|
  hr
private theorem m9t07p_03bbbbb_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 3
      48 1
      15385 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 3
      48 1
      4825 512 (m9t07p_03bbbbb_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_179 <|
  hr
private theorem m9t07p_03bbbbb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 3
      48 1
      15385 512 m9t07p_03bbbbb_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od3_191 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07p_03bbbbb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 3
      48 1
      4 1 m9t07p_03bbbbb_od3_boxes = true :=
  m9t07p_03bbbbb_od3_ok_s0 <|
  m9t07p_03bbbbb_od3_ok_s1 <|
  m9t07p_03bbbbb_od3_ok_s2 <|
  m9t07p_03bbbbb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
