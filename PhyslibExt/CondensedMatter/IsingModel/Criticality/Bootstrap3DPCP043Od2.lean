/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP043Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[13/10,131/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp043_od2_s0_0 :
    pcp043_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od2_s0_1 :
    pcp043_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od2_s0_2 :
    pcp043_odBoxOk 2
      ⟨50, 51, 16, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od2_s0_3 :
    pcp043_odBoxOk 2
      ⟨102, 103, 32, 45, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp043_od2_s0_4 :
    pcp043_odBoxOk 2
      ⟨824, 825, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp043_od2_s0_5 :
    pcp043_odBoxOk 2
      ⟨1650, 1651, 512, 51, 17, 4, true⟩ = true := by
  decide +kernel
def pcp043_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 15, 1, true⟩,
   ⟨102, 103, 32, 45, 14, 4, true⟩, ⟨824, 825, 256, 51, 14, 4, true⟩,
   ⟨1650, 1651, 512, 51, 17, 4, true⟩]
theorem pcp043_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp043_pPos pcp043_pNeg pcp043_pPosCol pcp043_pNegCol
      515 517 1300 1310 1000 2 48 1 1651 512 48 16 pcp043_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp043_od2_s0 :
    OnRect 515 517 1300 1310 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp043_alpha 48 1 2
        48 16 1651 512) :=
  pcp043_oddSeg 2 48 16 (by decide) 1651 512 (by decide)
    pcp043_od2_s0_boxes rfl pcp043_od2_s0_ok

theorem pcp043_od2_s1_0 :
    pcp043_odBoxOk 2
      ⟨2811, 2813, 512, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_1 :
    pcp043_odBoxOk 2
      ⟨2813, 2817, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_2 :
    pcp043_odBoxOk 2
      ⟨2817, 2825, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_3 :
    pcp043_odBoxOk 2
      ⟨2825, 2833, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_4 :
    pcp043_odBoxOk 2
      ⟨2833, 2849, 512, 43, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_5 :
    pcp043_odBoxOk 2
      ⟨2849, 2865, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_6 :
    pcp043_odBoxOk 2
      ⟨2865, 2881, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_7 :
    pcp043_odBoxOk 2
      ⟨2881, 2897, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_8 :
    pcp043_odBoxOk 2
      ⟨2897, 2913, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_9 :
    pcp043_odBoxOk 2
      ⟨2913, 2929, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_10 :
    pcp043_odBoxOk 2
      ⟨2929, 2945, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_11 :
    pcp043_odBoxOk 2
      ⟨2945, 2961, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_12 :
    pcp043_odBoxOk 2
      ⟨2961, 2977, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_13 :
    pcp043_odBoxOk 2
      ⟨2977, 2993, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_14 :
    pcp043_odBoxOk 2
      ⟨2993, 3009, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_15 :
    pcp043_odBoxOk 2
      ⟨3009, 3025, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_16 :
    pcp043_odBoxOk 2
      ⟨3025, 3057, 512, 43, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_17 :
    pcp043_odBoxOk 2
      ⟨3057, 3089, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_18 :
    pcp043_odBoxOk 2
      ⟨3089, 3121, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_19 :
    pcp043_odBoxOk 2
      ⟨3121, 3153, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_20 :
    pcp043_odBoxOk 2
      ⟨3153, 3185, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_21 :
    pcp043_odBoxOk 2
      ⟨3185, 3217, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_22 :
    pcp043_odBoxOk 2
      ⟨3217, 3249, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_23 :
    pcp043_odBoxOk 2
      ⟨3249, 3281, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_24 :
    pcp043_odBoxOk 2
      ⟨3281, 3313, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_25 :
    pcp043_odBoxOk 2
      ⟨3313, 3345, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_26 :
    pcp043_odBoxOk 2
      ⟨3345, 3377, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_27 :
    pcp043_odBoxOk 2
      ⟨3377, 3409, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_28 :
    pcp043_odBoxOk 2
      ⟨3409, 3441, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_29 :
    pcp043_odBoxOk 2
      ⟨3441, 3473, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_30 :
    pcp043_odBoxOk 2
      ⟨3473, 3505, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_31 :
    pcp043_odBoxOk 2
      ⟨3505, 3537, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_32 :
    pcp043_odBoxOk 2
      ⟨3537, 3569, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_33 :
    pcp043_odBoxOk 2
      ⟨3569, 3601, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_34 :
    pcp043_odBoxOk 2
      ⟨3601, 3633, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_35 :
    pcp043_odBoxOk 2
      ⟨3633, 3665, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_36 :
    pcp043_odBoxOk 2
      ⟨3665, 3697, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_37 :
    pcp043_odBoxOk 2
      ⟨3697, 3729, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_38 :
    pcp043_odBoxOk 2
      ⟨3729, 3761, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_39 :
    pcp043_odBoxOk 2
      ⟨3761, 3793, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_40 :
    pcp043_odBoxOk 2
      ⟨3793, 3825, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_41 :
    pcp043_odBoxOk 2
      ⟨3825, 3857, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_42 :
    pcp043_odBoxOk 2
      ⟨3857, 3889, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_43 :
    pcp043_odBoxOk 2
      ⟨3889, 3921, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_44 :
    pcp043_odBoxOk 2
      ⟨3921, 3953, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_45 :
    pcp043_odBoxOk 2
      ⟨3953, 3985, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_46 :
    pcp043_odBoxOk 2
      ⟨3985, 4017, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_47 :
    pcp043_odBoxOk 2
      ⟨4017, 4049, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_48 :
    pcp043_odBoxOk 2
      ⟨4049, 4081, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_49 :
    pcp043_odBoxOk 2
      ⟨4081, 4113, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_50 :
    pcp043_odBoxOk 2
      ⟨4113, 4145, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_51 :
    pcp043_odBoxOk 2
      ⟨4145, 4177, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_52 :
    pcp043_odBoxOk 2
      ⟨4177, 4209, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_53 :
    pcp043_odBoxOk 2
      ⟨4209, 4241, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_54 :
    pcp043_odBoxOk 2
      ⟨4241, 4273, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_55 :
    pcp043_odBoxOk 2
      ⟨4273, 4305, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_56 :
    pcp043_odBoxOk 2
      ⟨4305, 4337, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_57 :
    pcp043_odBoxOk 2
      ⟨4337, 4369, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_58 :
    pcp043_odBoxOk 2
      ⟨4369, 4401, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_59 :
    pcp043_odBoxOk 2
      ⟨4401, 4433, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_60 :
    pcp043_odBoxOk 2
      ⟨4433, 4497, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_61 :
    pcp043_odBoxOk 2
      ⟨4497, 4561, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_62 :
    pcp043_odBoxOk 2
      ⟨4561, 4625, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_63 :
    pcp043_odBoxOk 2
      ⟨4625, 4689, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_64 :
    pcp043_odBoxOk 2
      ⟨4689, 4753, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_65 :
    pcp043_odBoxOk 2
      ⟨4753, 4817, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_66 :
    pcp043_odBoxOk 2
      ⟨4817, 4881, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_67 :
    pcp043_odBoxOk 2
      ⟨4881, 4945, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_68 :
    pcp043_odBoxOk 2
      ⟨4945, 5009, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_69 :
    pcp043_odBoxOk 2
      ⟨5009, 5073, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_70 :
    pcp043_odBoxOk 2
      ⟨5073, 5137, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_71 :
    pcp043_odBoxOk 2
      ⟨5137, 5201, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_72 :
    pcp043_odBoxOk 2
      ⟨5201, 5265, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_73 :
    pcp043_odBoxOk 2
      ⟨5265, 5329, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_74 :
    pcp043_odBoxOk 2
      ⟨5329, 5393, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_75 :
    pcp043_odBoxOk 2
      ⟨5393, 5457, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_76 :
    pcp043_odBoxOk 2
      ⟨5457, 5521, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_77 :
    pcp043_odBoxOk 2
      ⟨5521, 5585, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_78 :
    pcp043_odBoxOk 2
      ⟨5585, 5649, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_79 :
    pcp043_odBoxOk 2
      ⟨5649, 5713, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_80 :
    pcp043_odBoxOk 2
      ⟨5713, 5777, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_81 :
    pcp043_odBoxOk 2
      ⟨5777, 5841, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_82 :
    pcp043_odBoxOk 2
      ⟨5841, 5905, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_83 :
    pcp043_odBoxOk 2
      ⟨5905, 6033, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_84 :
    pcp043_odBoxOk 2
      ⟨6033, 6161, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_85 :
    pcp043_odBoxOk 2
      ⟨6161, 6289, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_86 :
    pcp043_odBoxOk 2
      ⟨6289, 6417, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_87 :
    pcp043_odBoxOk 2
      ⟨6417, 6545, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_88 :
    pcp043_odBoxOk 2
      ⟨6545, 6673, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_89 :
    pcp043_odBoxOk 2
      ⟨6673, 6801, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_90 :
    pcp043_odBoxOk 2
      ⟨6801, 6929, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_91 :
    pcp043_odBoxOk 2
      ⟨6929, 7057, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_92 :
    pcp043_odBoxOk 2
      ⟨7057, 7185, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_93 :
    pcp043_odBoxOk 2
      ⟨7185, 7313, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_94 :
    pcp043_odBoxOk 2
      ⟨7313, 7441, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_95 :
    pcp043_odBoxOk 2
      ⟨7441, 7569, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_96 :
    pcp043_odBoxOk 2
      ⟨7569, 7697, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_97 :
    pcp043_odBoxOk 2
      ⟨7697, 7825, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_98 :
    pcp043_odBoxOk 2
      ⟨7825, 7953, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_99 :
    pcp043_odBoxOk 2
      ⟨7953, 8081, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_100 :
    pcp043_odBoxOk 2
      ⟨8081, 8337, 512, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_101 :
    pcp043_odBoxOk 2
      ⟨8337, 8593, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_102 :
    pcp043_odBoxOk 2
      ⟨8593, 8849, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_103 :
    pcp043_odBoxOk 2
      ⟨8849, 9105, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_104 :
    pcp043_odBoxOk 2
      ⟨9105, 9361, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_105 :
    pcp043_odBoxOk 2
      ⟨9361, 9617, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_106 :
    pcp043_odBoxOk 2
      ⟨9617, 9873, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_107 :
    pcp043_odBoxOk 2
      ⟨9873, 10129, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_108 :
    pcp043_odBoxOk 2
      ⟨10129, 10385, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_109 :
    pcp043_odBoxOk 2
      ⟨10385, 10641, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_110 :
    pcp043_odBoxOk 2
      ⟨10641, 10897, 512, 28, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_111 :
    pcp043_odBoxOk 2
      ⟨10897, 11153, 512, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_112 :
    pcp043_odBoxOk 2
      ⟨11153, 11409, 512, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_113 :
    pcp043_odBoxOk 2
      ⟨11409, 11665, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_114 :
    pcp043_odBoxOk 2
      ⟨11665, 11921, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_115 :
    pcp043_odBoxOk 2
      ⟨11921, 12433, 512, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_116 :
    pcp043_odBoxOk 2
      ⟨12433, 12945, 512, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_117 :
    pcp043_odBoxOk 2
      ⟨12945, 13457, 512, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_118 :
    pcp043_odBoxOk 2
      ⟨13457, 13969, 512, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_119 :
    pcp043_odBoxOk 2
      ⟨13969, 14481, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_120 :
    pcp043_odBoxOk 2
      ⟨14481, 14993, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_121 :
    pcp043_odBoxOk 2
      ⟨14993, 15505, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_122 :
    pcp043_odBoxOk 2
      ⟨15505, 16017, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_123 :
    pcp043_odBoxOk 2
      ⟨16017, 16529, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_124 :
    pcp043_odBoxOk 2
      ⟨16529, 17041, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_125 :
    pcp043_odBoxOk 2
      ⟨17041, 17553, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_126 :
    pcp043_odBoxOk 2
      ⟨17553, 18065, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_127 :
    pcp043_odBoxOk 2
      ⟨18065, 18577, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_128 :
    pcp043_odBoxOk 2
      ⟨18577, 19089, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_129 :
    pcp043_odBoxOk 2
      ⟨19089, 19601, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_130 :
    pcp043_odBoxOk 2
      ⟨19601, 20625, 512, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_131 :
    pcp043_odBoxOk 2
      ⟨20625, 21649, 512, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_132 :
    pcp043_odBoxOk 2
      ⟨21649, 22673, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_133 :
    pcp043_odBoxOk 2
      ⟨45346, 47249, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od2_s1_134 :
    pcp043_odBoxOk 2
      ⟨47249, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp043_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨2811, 2813, 512, 49, 13, 1, false⟩, ⟨2813, 2817, 512, 43, 13, 1, false⟩,
   ⟨2817, 2825, 512, 43, 13, 1, false⟩, ⟨2825, 2833, 512, 43, 12, 1, false⟩,
   ⟨2833, 2849, 512, 43, 15, 2, false⟩, ⟨2849, 2865, 512, 43, 13, 1, false⟩,
   ⟨2865, 2881, 512, 43, 11, 1, false⟩, ⟨2881, 2897, 512, 43, 11, 1, false⟩,
   ⟨2897, 2913, 512, 43, 11, 1, false⟩, ⟨2913, 2929, 512, 43, 11, 1, false⟩,
   ⟨2929, 2945, 512, 43, 11, 1, false⟩, ⟨2945, 2961, 512, 43, 10, 1, false⟩,
   ⟨2961, 2977, 512, 43, 10, 1, false⟩, ⟨2977, 2993, 512, 43, 10, 1, false⟩,
   ⟨2993, 3009, 512, 43, 10, 1, false⟩, ⟨3009, 3025, 512, 43, 9, 1, false⟩,
   ⟨3025, 3057, 512, 43, 13, 2, false⟩, ⟨3057, 3089, 512, 43, 11, 1, false⟩,
   ⟨3089, 3121, 512, 42, 11, 1, false⟩, ⟨3121, 3153, 512, 42, 11, 1, false⟩,
   ⟨3153, 3185, 512, 42, 10, 1, false⟩, ⟨3185, 3217, 512, 42, 10, 1, false⟩,
   ⟨3217, 3249, 512, 42, 9, 1, false⟩, ⟨3249, 3281, 512, 42, 9, 1, false⟩,
   ⟨3281, 3313, 512, 42, 9, 1, false⟩, ⟨3313, 3345, 512, 42, 9, 1, false⟩,
   ⟨3345, 3377, 512, 42, 9, 1, false⟩, ⟨3377, 3409, 512, 42, 9, 1, false⟩,
   ⟨3409, 3441, 512, 42, 9, 1, false⟩, ⟨3441, 3473, 512, 42, 9, 1, false⟩,
   ⟨3473, 3505, 512, 42, 9, 1, false⟩, ⟨3505, 3537, 512, 42, 9, 1, false⟩,
   ⟨3537, 3569, 512, 42, 9, 1, false⟩, ⟨3569, 3601, 512, 42, 9, 1, false⟩,
   ⟨3601, 3633, 512, 41, 9, 1, false⟩, ⟨3633, 3665, 512, 41, 9, 1, false⟩,
   ⟨3665, 3697, 512, 41, 9, 1, false⟩, ⟨3697, 3729, 512, 41, 9, 1, false⟩,
   ⟨3729, 3761, 512, 41, 9, 1, false⟩, ⟨3761, 3793, 512, 41, 8, 1, false⟩,
   ⟨3793, 3825, 512, 41, 8, 1, false⟩, ⟨3825, 3857, 512, 41, 8, 1, false⟩,
   ⟨3857, 3889, 512, 41, 8, 1, false⟩, ⟨3889, 3921, 512, 41, 8, 1, false⟩,
   ⟨3921, 3953, 512, 41, 8, 1, false⟩, ⟨3953, 3985, 512, 41, 7, 1, false⟩,
   ⟨3985, 4017, 512, 41, 7, 1, false⟩, ⟨4017, 4049, 512, 41, 7, 1, false⟩,
   ⟨4049, 4081, 512, 41, 7, 1, false⟩, ⟨4081, 4113, 512, 41, 7, 1, false⟩,
   ⟨4113, 4145, 512, 40, 7, 1, false⟩, ⟨4145, 4177, 512, 40, 7, 1, false⟩,
   ⟨4177, 4209, 512, 40, 7, 1, false⟩, ⟨4209, 4241, 512, 40, 7, 1, false⟩,
   ⟨4241, 4273, 512, 40, 7, 1, false⟩, ⟨4273, 4305, 512, 40, 7, 1, false⟩,
   ⟨4305, 4337, 512, 40, 7, 1, false⟩, ⟨4337, 4369, 512, 40, 7, 1, false⟩,
   ⟨4369, 4401, 512, 40, 7, 1, false⟩, ⟨4401, 4433, 512, 40, 7, 1, false⟩]
def pcp043_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨4433, 4497, 512, 40, 11, 1, false⟩, ⟨4497, 4561, 512, 40, 9, 1, false⟩,
   ⟨4561, 4625, 512, 40, 9, 1, false⟩, ⟨4625, 4689, 512, 39, 8, 1, false⟩,
   ⟨4689, 4753, 512, 39, 8, 1, false⟩, ⟨4753, 4817, 512, 39, 7, 1, false⟩,
   ⟨4817, 4881, 512, 39, 7, 1, false⟩, ⟨4881, 4945, 512, 39, 7, 1, false⟩,
   ⟨4945, 5009, 512, 39, 7, 1, false⟩, ⟨5009, 5073, 512, 39, 7, 1, false⟩,
   ⟨5073, 5137, 512, 39, 7, 1, false⟩, ⟨5137, 5201, 512, 38, 7, 1, false⟩,
   ⟨5201, 5265, 512, 38, 7, 1, false⟩, ⟨5265, 5329, 512, 38, 7, 1, false⟩,
   ⟨5329, 5393, 512, 38, 7, 1, false⟩, ⟨5393, 5457, 512, 38, 6, 1, false⟩,
   ⟨5457, 5521, 512, 38, 6, 1, false⟩, ⟨5521, 5585, 512, 38, 5, 1, false⟩,
   ⟨5585, 5649, 512, 38, 5, 1, false⟩, ⟨5649, 5713, 512, 37, 5, 1, false⟩,
   ⟨5713, 5777, 512, 37, 5, 1, false⟩, ⟨5777, 5841, 512, 37, 5, 1, false⟩,
   ⟨5841, 5905, 512, 37, 5, 1, false⟩, ⟨5905, 6033, 512, 37, 8, 1, false⟩,
   ⟨6033, 6161, 512, 37, 7, 1, false⟩, ⟨6161, 6289, 512, 36, 7, 1, false⟩,
   ⟨6289, 6417, 512, 36, 6, 1, false⟩, ⟨6417, 6545, 512, 36, 6, 1, false⟩,
   ⟨6545, 6673, 512, 36, 5, 1, false⟩, ⟨6673, 6801, 512, 35, 5, 1, false⟩,
   ⟨6801, 6929, 512, 35, 5, 1, false⟩, ⟨6929, 7057, 512, 35, 5, 1, false⟩,
   ⟨7057, 7185, 512, 35, 5, 1, false⟩, ⟨7185, 7313, 512, 34, 5, 1, false⟩,
   ⟨7313, 7441, 512, 34, 5, 1, false⟩, ⟨7441, 7569, 512, 34, 5, 1, false⟩,
   ⟨7569, 7697, 512, 34, 5, 1, false⟩, ⟨7697, 7825, 512, 33, 5, 1, false⟩,
   ⟨7825, 7953, 512, 33, 5, 1, false⟩, ⟨7953, 8081, 512, 33, 5, 1, false⟩,
   ⟨8081, 8337, 512, 33, 7, 1, false⟩, ⟨8337, 8593, 512, 32, 6, 1, false⟩,
   ⟨8593, 8849, 512, 32, 5, 1, false⟩, ⟨8849, 9105, 512, 31, 5, 1, false⟩,
   ⟨9105, 9361, 512, 31, 5, 1, false⟩, ⟨9361, 9617, 512, 30, 5, 1, false⟩,
   ⟨9617, 9873, 512, 30, 5, 1, false⟩, ⟨9873, 10129, 512, 29, 5, 1, false⟩,
   ⟨10129, 10385, 512, 29, 5, 1, false⟩, ⟨10385, 10641, 512, 28, 5, 1, false⟩,
   ⟨10641, 10897, 512, 28, 4, 1, false⟩, ⟨10897, 11153, 512, 27, 4, 1, false⟩,
   ⟨11153, 11409, 512, 27, 4, 1, false⟩, ⟨11409, 11665, 512, 26, 5, 0, false⟩,
   ⟨11665, 11921, 512, 26, 5, 0, false⟩, ⟨11921, 12433, 512, 25, 7, 1, false⟩,
   ⟨12433, 12945, 512, 24, 5, 1, false⟩, ⟨12945, 13457, 512, 23, 5, 1, false⟩,
   ⟨13457, 13969, 512, 22, 5, 1, false⟩, ⟨13969, 14481, 512, 21, 5, 0, false⟩]
def pcp043_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨14481, 14993, 512, 20, 5, 0, false⟩, ⟨14993, 15505, 512, 19, 5, 0, false⟩,
   ⟨15505, 16017, 512, 18, 5, 0, false⟩, ⟨16017, 16529, 512, 17, 5, 0, false⟩,
   ⟨16529, 17041, 512, 16, 5, 0, false⟩, ⟨17041, 17553, 512, 15, 4, 0, false⟩,
   ⟨17553, 18065, 512, 14, 4, 0, false⟩, ⟨18065, 18577, 512, 13, 4, 0, false⟩,
   ⟨18577, 19089, 512, 12, 4, 0, false⟩, ⟨19089, 19601, 512, 11, 4, 0, false⟩,
   ⟨19601, 20625, 512, 10, 7, 1, false⟩, ⟨20625, 21649, 512, 8, 6, 0, false⟩,
   ⟨21649, 22673, 512, 6, 5, 0, false⟩, ⟨45346, 47249, 1024, 4, 4, 0, false⟩,
   ⟨47249, 49152, 1024, 2, 2, 0, false⟩]
def pcp043_od2_s1_boxes : List OddFastBox :=
  pcp043_od2_s1_boxes_c0 ++ pcp043_od2_s1_boxes_c1 ++ pcp043_od2_s1_boxes_c2
private theorem pcp043_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp043_pPos pcp043_pNeg pcp043_pPosCol pcp043_pNegCol
      515 517 1300 1310 1000 2 48 1 49152 1024
      4433 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp043_pPos pcp043_pNeg pcp043_pPosCol pcp043_pNegCol
      515 517 1300 1310 1000 2 48 1 49152 1024
      2811 512 (pcp043_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_59 <|
  hr
private theorem pcp043_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp043_pPos pcp043_pNeg pcp043_pPosCol pcp043_pNegCol
      515 517 1300 1310 1000 2 48 1 49152 1024
      14481 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp043_pPos pcp043_pNeg pcp043_pPosCol pcp043_pNegCol
      515 517 1300 1310 1000 2 48 1 49152 1024
      4433 512 (pcp043_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_119 <|
  hr
private theorem pcp043_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp043_pPos pcp043_pNeg pcp043_pPosCol pcp043_pNegCol
      515 517 1300 1310 1000 2 48 1 49152 1024
      14481 512 pcp043_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od2_s1_134 <|
  checkOddSegFast_nil (by decide)
theorem pcp043_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp043_pPos pcp043_pNeg pcp043_pPosCol pcp043_pNegCol
      515 517 1300 1310 1000 2 48 1 49152 1024
      2811 512 pcp043_od2_s1_boxes = true :=
  pcp043_od2_s1_ok_s0 <|
  pcp043_od2_s1_ok_s1 <|
  pcp043_od2_s1_ok_last

theorem pcp043_od2_s1 :
    OnRect 515 517 1300 1310 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp043_alpha 48 1 2
        2811 512 49152 1024) :=
  pcp043_oddSeg 2 2811 512 (by decide) 49152 1024 (by decide)
    pcp043_od2_s1_boxes rfl pcp043_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
