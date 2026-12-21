/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP097Core

/-!
# Parent Odd Continuum Chunk 3 for `[64/125,1027/2000]x[61/50,491/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp097_od3_s0_0 :
    pcp097_odBoxOk 3
      ⟨64, 65, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp097_od3_s0_1 :
    pcp097_odBoxOk 3
      ⟨65, 66, 16, 44, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp097_od3_s0_2 :
    pcp097_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp097_od3_s0_3 :
    pcp097_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp097_od3_s0_4 :
    pcp097_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp097_od3_s0_5 :
    pcp097_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp097_od3_s0_6 :
    pcp097_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp097_od3_s0_7 :
    pcp097_odBoxOk 3
      ⟨274, 275, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp097_od3_s0_8 :
    pcp097_odBoxOk 3
      ⟨275, 276, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp097_od3_s0_9 :
    pcp097_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp097_od3_s0_10 :
    pcp097_odBoxOk 3
      ⟨554, 555, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp097_od3_s0_11 :
    pcp097_odBoxOk 3
      ⟨2220, 2221, 512, 50, 17, 5, true⟩ = true := by
  decide +kernel
def pcp097_od3_s0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 13, 1, true⟩, ⟨65, 66, 16, 44, 12, 4, true⟩, ⟨132, 133, 32, 44, 12, 1, true⟩,
   ⟨133, 134, 32, 44, 12, 1, true⟩, ⟨134, 135, 32, 44, 12, 1, true⟩,
   ⟨135, 136, 32, 44, 13, 1, true⟩, ⟨136, 137, 32, 44, 14, 1, true⟩,
   ⟨274, 275, 64, 44, 14, 1, true⟩, ⟨275, 276, 64, 44, 15, 1, true⟩,
   ⟨276, 277, 64, 44, 14, 4, true⟩, ⟨554, 555, 128, 44, 16, 4, true⟩,
   ⟨2220, 2221, 512, 50, 17, 5, true⟩]
theorem pcp097_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp097_pPos pcp097_pNeg pcp097_pPosCol pcp097_pNegCol
      1024 1027 2440 2455 2000 3 48 1 2221 512 64 16 pcp097_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp097_od3_s0 :
    OnRect 1024 1027 2440 2455 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp097_alpha 48 1 3
        64 16 2221 512) :=
  pcp097_oddSeg 3 64 16 (by decide) 2221 512 (by decide)
    pcp097_od3_s0_boxes rfl pcp097_od3_s0_ok

theorem pcp097_od3_s1_0 :
    pcp097_odBoxOk 3
      ⟨2453, 2455, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_1 :
    pcp097_odBoxOk 3
      ⟨2455, 2459, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_2 :
    pcp097_odBoxOk 3
      ⟨2459, 2467, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_3 :
    pcp097_odBoxOk 3
      ⟨2467, 2475, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_4 :
    pcp097_odBoxOk 3
      ⟨2475, 2483, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_5 :
    pcp097_odBoxOk 3
      ⟨2483, 2491, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_6 :
    pcp097_odBoxOk 3
      ⟨2491, 2507, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_7 :
    pcp097_odBoxOk 3
      ⟨2507, 2523, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_8 :
    pcp097_odBoxOk 3
      ⟨2523, 2539, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_9 :
    pcp097_odBoxOk 3
      ⟨2539, 2555, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_10 :
    pcp097_odBoxOk 3
      ⟨2555, 2571, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_11 :
    pcp097_odBoxOk 3
      ⟨2571, 2587, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_12 :
    pcp097_odBoxOk 3
      ⟨2587, 2603, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_13 :
    pcp097_odBoxOk 3
      ⟨2603, 2619, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_14 :
    pcp097_odBoxOk 3
      ⟨2619, 2635, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_15 :
    pcp097_odBoxOk 3
      ⟨2635, 2651, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_16 :
    pcp097_odBoxOk 3
      ⟨2651, 2683, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_17 :
    pcp097_odBoxOk 3
      ⟨2683, 2715, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_18 :
    pcp097_odBoxOk 3
      ⟨2715, 2747, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_19 :
    pcp097_odBoxOk 3
      ⟨2747, 2779, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_20 :
    pcp097_odBoxOk 3
      ⟨2779, 2811, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_21 :
    pcp097_odBoxOk 3
      ⟨2811, 2843, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_22 :
    pcp097_odBoxOk 3
      ⟨2843, 2875, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_23 :
    pcp097_odBoxOk 3
      ⟨2875, 2907, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_24 :
    pcp097_odBoxOk 3
      ⟨2907, 2939, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_25 :
    pcp097_odBoxOk 3
      ⟨2939, 2971, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_26 :
    pcp097_odBoxOk 3
      ⟨2971, 3003, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_27 :
    pcp097_odBoxOk 3
      ⟨3003, 3035, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_28 :
    pcp097_odBoxOk 3
      ⟨3035, 3067, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_29 :
    pcp097_odBoxOk 3
      ⟨3067, 3099, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_30 :
    pcp097_odBoxOk 3
      ⟨3099, 3131, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_31 :
    pcp097_odBoxOk 3
      ⟨3131, 3163, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_32 :
    pcp097_odBoxOk 3
      ⟨3163, 3195, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_33 :
    pcp097_odBoxOk 3
      ⟨3195, 3227, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_34 :
    pcp097_odBoxOk 3
      ⟨3227, 3259, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_35 :
    pcp097_odBoxOk 3
      ⟨3259, 3291, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_36 :
    pcp097_odBoxOk 3
      ⟨3291, 3323, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_37 :
    pcp097_odBoxOk 3
      ⟨3323, 3355, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_38 :
    pcp097_odBoxOk 3
      ⟨3355, 3387, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_39 :
    pcp097_odBoxOk 3
      ⟨3387, 3419, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_40 :
    pcp097_odBoxOk 3
      ⟨3419, 3451, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_41 :
    pcp097_odBoxOk 3
      ⟨3451, 3483, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_42 :
    pcp097_odBoxOk 3
      ⟨3483, 3515, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_43 :
    pcp097_odBoxOk 3
      ⟨3515, 3547, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_44 :
    pcp097_odBoxOk 3
      ⟨3547, 3579, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_45 :
    pcp097_odBoxOk 3
      ⟨3579, 3611, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_46 :
    pcp097_odBoxOk 3
      ⟨3611, 3643, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_47 :
    pcp097_odBoxOk 3
      ⟨3643, 3675, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_48 :
    pcp097_odBoxOk 3
      ⟨3675, 3707, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_49 :
    pcp097_odBoxOk 3
      ⟨3707, 3739, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_50 :
    pcp097_odBoxOk 3
      ⟨3739, 3771, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_51 :
    pcp097_odBoxOk 3
      ⟨3771, 3803, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_52 :
    pcp097_odBoxOk 3
      ⟨3803, 3835, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_53 :
    pcp097_odBoxOk 3
      ⟨3835, 3867, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_54 :
    pcp097_odBoxOk 3
      ⟨3867, 3899, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_55 :
    pcp097_odBoxOk 3
      ⟨3899, 3931, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_56 :
    pcp097_odBoxOk 3
      ⟨3931, 3963, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_57 :
    pcp097_odBoxOk 3
      ⟨3963, 3995, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_58 :
    pcp097_odBoxOk 3
      ⟨3995, 4027, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_59 :
    pcp097_odBoxOk 3
      ⟨4027, 4059, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_60 :
    pcp097_odBoxOk 3
      ⟨4059, 4091, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_61 :
    pcp097_odBoxOk 3
      ⟨4091, 4123, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_62 :
    pcp097_odBoxOk 3
      ⟨4123, 4155, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_63 :
    pcp097_odBoxOk 3
      ⟨4155, 4187, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_64 :
    pcp097_odBoxOk 3
      ⟨4187, 4219, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_65 :
    pcp097_odBoxOk 3
      ⟨4219, 4251, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_66 :
    pcp097_odBoxOk 3
      ⟨4251, 4283, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_67 :
    pcp097_odBoxOk 3
      ⟨4283, 4315, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_68 :
    pcp097_odBoxOk 3
      ⟨4315, 4347, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_69 :
    pcp097_odBoxOk 3
      ⟨4347, 4379, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_70 :
    pcp097_odBoxOk 3
      ⟨4379, 4411, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_71 :
    pcp097_odBoxOk 3
      ⟨4411, 4443, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_72 :
    pcp097_odBoxOk 3
      ⟨4443, 4507, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_73 :
    pcp097_odBoxOk 3
      ⟨4507, 4571, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_74 :
    pcp097_odBoxOk 3
      ⟨4571, 4635, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_75 :
    pcp097_odBoxOk 3
      ⟨4635, 4699, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_76 :
    pcp097_odBoxOk 3
      ⟨4699, 4763, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_77 :
    pcp097_odBoxOk 3
      ⟨4763, 4827, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_78 :
    pcp097_odBoxOk 3
      ⟨4827, 4891, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_79 :
    pcp097_odBoxOk 3
      ⟨4891, 4955, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_80 :
    pcp097_odBoxOk 3
      ⟨4955, 5019, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_81 :
    pcp097_odBoxOk 3
      ⟨5019, 5083, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_82 :
    pcp097_odBoxOk 3
      ⟨5083, 5147, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_83 :
    pcp097_odBoxOk 3
      ⟨5147, 5211, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_84 :
    pcp097_odBoxOk 3
      ⟨5211, 5275, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_85 :
    pcp097_odBoxOk 3
      ⟨5275, 5339, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_86 :
    pcp097_odBoxOk 3
      ⟨5339, 5467, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_87 :
    pcp097_odBoxOk 3
      ⟨5467, 5595, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_88 :
    pcp097_odBoxOk 3
      ⟨5595, 5723, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_89 :
    pcp097_odBoxOk 3
      ⟨5723, 5851, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_90 :
    pcp097_odBoxOk 3
      ⟨5851, 5979, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_91 :
    pcp097_odBoxOk 3
      ⟨5979, 6107, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_92 :
    pcp097_odBoxOk 3
      ⟨6107, 6235, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_93 :
    pcp097_odBoxOk 3
      ⟨6235, 6363, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_94 :
    pcp097_odBoxOk 3
      ⟨6363, 6491, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_95 :
    pcp097_odBoxOk 3
      ⟨6491, 6619, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_96 :
    pcp097_odBoxOk 3
      ⟨6619, 6747, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_97 :
    pcp097_odBoxOk 3
      ⟨6747, 6875, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_98 :
    pcp097_odBoxOk 3
      ⟨6875, 7003, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_99 :
    pcp097_odBoxOk 3
      ⟨7003, 7259, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_100 :
    pcp097_odBoxOk 3
      ⟨7259, 7515, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_101 :
    pcp097_odBoxOk 3
      ⟨7515, 7771, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_102 :
    pcp097_odBoxOk 3
      ⟨7771, 8027, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_103 :
    pcp097_odBoxOk 3
      ⟨8027, 8283, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_104 :
    pcp097_odBoxOk 3
      ⟨8283, 8539, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_105 :
    pcp097_odBoxOk 3
      ⟨8539, 8795, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_106 :
    pcp097_odBoxOk 3
      ⟨8795, 9051, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_107 :
    pcp097_odBoxOk 3
      ⟨9051, 9307, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_108 :
    pcp097_odBoxOk 3
      ⟨9307, 9563, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_109 :
    pcp097_odBoxOk 3
      ⟨9563, 9819, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_110 :
    pcp097_odBoxOk 3
      ⟨9819, 10075, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_111 :
    pcp097_odBoxOk 3
      ⟨10075, 10587, 512, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_112 :
    pcp097_odBoxOk 3
      ⟨10587, 11099, 512, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_113 :
    pcp097_odBoxOk 3
      ⟨11099, 11611, 512, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_114 :
    pcp097_odBoxOk 3
      ⟨11611, 12123, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_115 :
    pcp097_odBoxOk 3
      ⟨12123, 12635, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_116 :
    pcp097_odBoxOk 3
      ⟨12635, 13147, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_117 :
    pcp097_odBoxOk 3
      ⟨13147, 13659, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_118 :
    pcp097_odBoxOk 3
      ⟨13659, 14171, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_119 :
    pcp097_odBoxOk 3
      ⟨14171, 14683, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_120 :
    pcp097_odBoxOk 3
      ⟨14683, 15195, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_121 :
    pcp097_odBoxOk 3
      ⟨15195, 15707, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_122 :
    pcp097_odBoxOk 3
      ⟨15707, 16219, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_123 :
    pcp097_odBoxOk 3
      ⟨16219, 16731, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_124 :
    pcp097_odBoxOk 3
      ⟨16731, 17755, 512, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_125 :
    pcp097_odBoxOk 3
      ⟨17755, 18779, 512, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_126 :
    pcp097_odBoxOk 3
      ⟨18779, 19803, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_127 :
    pcp097_odBoxOk 3
      ⟨19803, 20827, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_128 :
    pcp097_odBoxOk 3
      ⟨20827, 21851, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_129 :
    pcp097_odBoxOk 3
      ⟨21851, 22875, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_130 :
    pcp097_odBoxOk 3
      ⟨45750, 47451, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od3_s1_131 :
    pcp097_odBoxOk 3
      ⟨47451, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp097_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨2453, 2455, 512, 50, 15, 1, false⟩, ⟨2455, 2459, 512, 44, 14, 1, false⟩,
   ⟨2459, 2467, 512, 44, 15, 1, false⟩, ⟨2467, 2475, 512, 44, 14, 1, false⟩,
   ⟨2475, 2483, 512, 44, 13, 1, false⟩, ⟨2483, 2491, 512, 44, 12, 1, false⟩,
   ⟨2491, 2507, 512, 44, 14, 1, false⟩, ⟨2507, 2523, 512, 44, 13, 1, false⟩,
   ⟨2523, 2539, 512, 44, 12, 1, false⟩, ⟨2539, 2555, 512, 44, 12, 1, false⟩,
   ⟨2555, 2571, 512, 44, 11, 1, false⟩, ⟨2571, 2587, 512, 43, 11, 1, false⟩,
   ⟨2587, 2603, 512, 43, 11, 1, false⟩, ⟨2603, 2619, 512, 43, 11, 1, false⟩,
   ⟨2619, 2635, 512, 43, 11, 1, false⟩, ⟨2635, 2651, 512, 43, 10, 1, false⟩,
   ⟨2651, 2683, 512, 43, 12, 1, false⟩, ⟨2683, 2715, 512, 43, 12, 1, false⟩,
   ⟨2715, 2747, 512, 43, 11, 1, false⟩, ⟨2747, 2779, 512, 43, 11, 1, false⟩,
   ⟨2779, 2811, 512, 43, 11, 1, false⟩, ⟨2811, 2843, 512, 43, 10, 1, false⟩,
   ⟨2843, 2875, 512, 43, 10, 1, false⟩, ⟨2875, 2907, 512, 43, 10, 1, false⟩,
   ⟨2907, 2939, 512, 43, 10, 1, false⟩, ⟨2939, 2971, 512, 43, 10, 1, false⟩,
   ⟨2971, 3003, 512, 43, 10, 1, false⟩, ⟨3003, 3035, 512, 43, 10, 1, false⟩,
   ⟨3035, 3067, 512, 43, 10, 1, false⟩, ⟨3067, 3099, 512, 43, 10, 1, false⟩,
   ⟨3099, 3131, 512, 42, 9, 1, false⟩, ⟨3131, 3163, 512, 42, 9, 1, false⟩,
   ⟨3163, 3195, 512, 42, 9, 1, false⟩, ⟨3195, 3227, 512, 42, 9, 1, false⟩,
   ⟨3227, 3259, 512, 42, 9, 1, false⟩, ⟨3259, 3291, 512, 42, 9, 1, false⟩,
   ⟨3291, 3323, 512, 42, 9, 1, false⟩, ⟨3323, 3355, 512, 42, 9, 1, false⟩,
   ⟨3355, 3387, 512, 42, 9, 1, false⟩, ⟨3387, 3419, 512, 42, 9, 1, false⟩,
   ⟨3419, 3451, 512, 42, 9, 1, false⟩, ⟨3451, 3483, 512, 42, 9, 1, false⟩,
   ⟨3483, 3515, 512, 42, 9, 1, false⟩, ⟨3515, 3547, 512, 42, 9, 1, false⟩,
   ⟨3547, 3579, 512, 42, 9, 1, false⟩, ⟨3579, 3611, 512, 42, 9, 1, false⟩,
   ⟨3611, 3643, 512, 41, 9, 1, false⟩, ⟨3643, 3675, 512, 41, 9, 1, false⟩,
   ⟨3675, 3707, 512, 41, 9, 1, false⟩, ⟨3707, 3739, 512, 41, 9, 1, false⟩,
   ⟨3739, 3771, 512, 41, 9, 1, false⟩, ⟨3771, 3803, 512, 41, 9, 1, false⟩,
   ⟨3803, 3835, 512, 41, 9, 1, false⟩, ⟨3835, 3867, 512, 41, 9, 1, false⟩,
   ⟨3867, 3899, 512, 41, 9, 1, false⟩, ⟨3899, 3931, 512, 41, 9, 1, false⟩,
   ⟨3931, 3963, 512, 41, 9, 1, false⟩, ⟨3963, 3995, 512, 41, 9, 1, false⟩,
   ⟨3995, 4027, 512, 41, 9, 1, false⟩, ⟨4027, 4059, 512, 41, 9, 1, false⟩]
def pcp097_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨4059, 4091, 512, 41, 9, 1, false⟩, ⟨4091, 4123, 512, 41, 9, 1, false⟩,
   ⟨4123, 4155, 512, 40, 9, 1, false⟩, ⟨4155, 4187, 512, 40, 9, 1, false⟩,
   ⟨4187, 4219, 512, 40, 8, 1, false⟩, ⟨4219, 4251, 512, 40, 8, 1, false⟩,
   ⟨4251, 4283, 512, 40, 8, 1, false⟩, ⟨4283, 4315, 512, 40, 8, 1, false⟩,
   ⟨4315, 4347, 512, 40, 8, 1, false⟩, ⟨4347, 4379, 512, 40, 8, 1, false⟩,
   ⟨4379, 4411, 512, 40, 8, 1, false⟩, ⟨4411, 4443, 512, 40, 8, 1, false⟩,
   ⟨4443, 4507, 512, 40, 10, 1, false⟩, ⟨4507, 4571, 512, 40, 9, 1, false⟩,
   ⟨4571, 4635, 512, 40, 8, 1, false⟩, ⟨4635, 4699, 512, 39, 8, 1, false⟩,
   ⟨4699, 4763, 512, 39, 8, 1, false⟩, ⟨4763, 4827, 512, 39, 7, 1, false⟩,
   ⟨4827, 4891, 512, 39, 7, 1, false⟩, ⟨4891, 4955, 512, 39, 7, 1, false⟩,
   ⟨4955, 5019, 512, 39, 7, 1, false⟩, ⟨5019, 5083, 512, 39, 7, 1, false⟩,
   ⟨5083, 5147, 512, 39, 7, 1, false⟩, ⟨5147, 5211, 512, 38, 6, 1, false⟩,
   ⟨5211, 5275, 512, 38, 6, 1, false⟩, ⟨5275, 5339, 512, 38, 6, 1, false⟩,
   ⟨5339, 5467, 512, 38, 9, 1, false⟩, ⟨5467, 5595, 512, 38, 7, 1, false⟩,
   ⟨5595, 5723, 512, 38, 7, 1, false⟩, ⟨5723, 5851, 512, 37, 7, 1, false⟩,
   ⟨5851, 5979, 512, 37, 6, 1, false⟩, ⟨5979, 6107, 512, 37, 6, 1, false⟩,
   ⟨6107, 6235, 512, 37, 6, 1, false⟩, ⟨6235, 6363, 512, 36, 6, 1, false⟩,
   ⟨6363, 6491, 512, 36, 5, 1, false⟩, ⟨6491, 6619, 512, 36, 5, 1, false⟩,
   ⟨6619, 6747, 512, 36, 5, 1, false⟩, ⟨6747, 6875, 512, 35, 5, 1, false⟩,
   ⟨6875, 7003, 512, 35, 5, 1, false⟩, ⟨7003, 7259, 512, 35, 7, 1, false⟩,
   ⟨7259, 7515, 512, 34, 6, 1, false⟩, ⟨7515, 7771, 512, 34, 6, 1, false⟩,
   ⟨7771, 8027, 512, 33, 6, 1, false⟩, ⟨8027, 8283, 512, 33, 5, 1, false⟩,
   ⟨8283, 8539, 512, 32, 5, 1, false⟩, ⟨8539, 8795, 512, 32, 5, 1, false⟩,
   ⟨8795, 9051, 512, 31, 5, 1, false⟩, ⟨9051, 9307, 512, 31, 6, 0, false⟩,
   ⟨9307, 9563, 512, 30, 5, 0, false⟩, ⟨9563, 9819, 512, 30, 5, 0, false⟩,
   ⟨9819, 10075, 512, 29, 5, 0, false⟩, ⟨10075, 10587, 512, 29, 7, 1, false⟩,
   ⟨10587, 11099, 512, 28, 6, 1, false⟩, ⟨11099, 11611, 512, 27, 7, 0, false⟩,
   ⟨11611, 12123, 512, 26, 6, 0, false⟩, ⟨12123, 12635, 512, 25, 5, 0, false⟩,
   ⟨12635, 13147, 512, 24, 5, 0, false⟩, ⟨13147, 13659, 512, 23, 5, 0, false⟩,
   ⟨13659, 14171, 512, 22, 5, 0, false⟩, ⟨14171, 14683, 512, 21, 4, 0, false⟩]
def pcp097_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨14683, 15195, 512, 20, 4, 0, false⟩, ⟨15195, 15707, 512, 19, 4, 0, false⟩,
   ⟨15707, 16219, 512, 18, 4, 0, false⟩, ⟨16219, 16731, 512, 17, 4, 0, false⟩,
   ⟨16731, 17755, 512, 16, 7, 0, false⟩, ⟨17755, 18779, 512, 14, 6, 0, false⟩,
   ⟨18779, 19803, 512, 12, 5, 0, false⟩, ⟨19803, 20827, 512, 10, 5, 0, false⟩,
   ⟨20827, 21851, 512, 8, 5, 0, false⟩, ⟨21851, 22875, 512, 6, 4, 0, false⟩,
   ⟨45750, 47451, 1024, 4, 4, 0, false⟩, ⟨47451, 49152, 1024, 2, 2, 0, false⟩]
def pcp097_od3_s1_boxes : List OddFastBox :=
  pcp097_od3_s1_boxes_c0 ++ pcp097_od3_s1_boxes_c1 ++ pcp097_od3_s1_boxes_c2
private theorem pcp097_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp097_pPos pcp097_pNeg pcp097_pPosCol pcp097_pNegCol
      1024 1027 2440 2455 2000 3 48 1 49152 1024
      4059 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp097_pPos pcp097_pNeg pcp097_pPosCol pcp097_pNegCol
      1024 1027 2440 2455 2000 3 48 1 49152 1024
      2453 512 (pcp097_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_59 <|
  hr
private theorem pcp097_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp097_pPos pcp097_pNeg pcp097_pPosCol pcp097_pNegCol
      1024 1027 2440 2455 2000 3 48 1 49152 1024
      14683 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp097_pPos pcp097_pNeg pcp097_pPosCol pcp097_pNegCol
      1024 1027 2440 2455 2000 3 48 1 49152 1024
      4059 512 (pcp097_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_119 <|
  hr
private theorem pcp097_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp097_pPos pcp097_pNeg pcp097_pPosCol pcp097_pNegCol
      1024 1027 2440 2455 2000 3 48 1 49152 1024
      14683 512 pcp097_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od3_s1_131 <|
  checkOddSegFast_nil (by decide)
theorem pcp097_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp097_pPos pcp097_pNeg pcp097_pPosCol pcp097_pNegCol
      1024 1027 2440 2455 2000 3 48 1 49152 1024
      2453 512 pcp097_od3_s1_boxes = true :=
  pcp097_od3_s1_ok_s0 <|
  pcp097_od3_s1_ok_s1 <|
  pcp097_od3_s1_ok_last

theorem pcp097_od3_s1 :
    OnRect 1024 1027 2440 2455 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp097_alpha 48 1 3
        2453 512 49152 1024) :=
  pcp097_oddSeg 3 2453 512 (by decide) 49152 1024 (by decide)
    pcp097_od3_s1_boxes rfl pcp097_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
