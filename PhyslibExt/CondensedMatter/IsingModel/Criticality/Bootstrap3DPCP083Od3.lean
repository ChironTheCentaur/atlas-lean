/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP083Core

/-!
# Parent Odd Continuum Chunk 3 for `[64/125,1027/2000]x[249/200,251/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp083_od3_s0_0 :
    pcp083_odBoxOk 3
      ⟨64, 65, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp083_od3_s0_1 :
    pcp083_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp083_od3_s0_2 :
    pcp083_odBoxOk 3
      ⟨131, 132, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp083_od3_s0_3 :
    pcp083_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp083_od3_s0_4 :
    pcp083_odBoxOk 3
      ⟨266, 267, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp083_od3_s0_5 :
    pcp083_odBoxOk 3
      ⟨267, 268, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp083_od3_s0_6 :
    pcp083_odBoxOk 3
      ⟨536, 537, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp083_od3_s0_7 :
    pcp083_odBoxOk 3
      ⟨2148, 2149, 512, 50, 18, 4, true⟩ = true := by
  decide +kernel
def pcp083_od3_s0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 14, 4, true⟩, ⟨130, 131, 32, 44, 13, 1, true⟩,
   ⟨131, 132, 32, 44, 14, 1, true⟩, ⟨132, 133, 32, 44, 13, 4, true⟩,
   ⟨266, 267, 64, 44, 16, 1, true⟩, ⟨267, 268, 64, 44, 14, 4, true⟩,
   ⟨536, 537, 128, 44, 15, 4, true⟩, ⟨2148, 2149, 512, 50, 18, 4, true⟩]
theorem pcp083_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp083_pPos pcp083_pNeg pcp083_pPosCol pcp083_pNegCol
      1024 1027 2490 2510 2000 3 48 1 2149 512 64 16 pcp083_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp083_od3_s0 :
    OnRect 1024 1027 2490 2510 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp083_alpha 48 1 3
        64 16 2149 512) :=
  pcp083_oddSeg 3 64 16 (by decide) 2149 512 (by decide)
    pcp083_od3_s0_boxes rfl pcp083_od3_s0_ok

theorem pcp083_od3_s1_0 :
    pcp083_odBoxOk 3
      ⟨2525, 2527, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_1 :
    pcp083_odBoxOk 3
      ⟨2527, 2531, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_2 :
    pcp083_odBoxOk 3
      ⟨2531, 2539, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_3 :
    pcp083_odBoxOk 3
      ⟨2539, 2547, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_4 :
    pcp083_odBoxOk 3
      ⟨2547, 2563, 512, 44, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_5 :
    pcp083_odBoxOk 3
      ⟨2563, 2579, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_6 :
    pcp083_odBoxOk 3
      ⟨2579, 2595, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_7 :
    pcp083_odBoxOk 3
      ⟨2595, 2611, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_8 :
    pcp083_odBoxOk 3
      ⟨2611, 2627, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_9 :
    pcp083_odBoxOk 3
      ⟨2627, 2643, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_10 :
    pcp083_odBoxOk 3
      ⟨2643, 2659, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_11 :
    pcp083_odBoxOk 3
      ⟨2659, 2675, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_12 :
    pcp083_odBoxOk 3
      ⟨2675, 2707, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_13 :
    pcp083_odBoxOk 3
      ⟨2707, 2739, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_14 :
    pcp083_odBoxOk 3
      ⟨2739, 2771, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_15 :
    pcp083_odBoxOk 3
      ⟨2771, 2803, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_16 :
    pcp083_odBoxOk 3
      ⟨2803, 2835, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_17 :
    pcp083_odBoxOk 3
      ⟨2835, 2867, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_18 :
    pcp083_odBoxOk 3
      ⟨2867, 2899, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_19 :
    pcp083_odBoxOk 3
      ⟨2899, 2931, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_20 :
    pcp083_odBoxOk 3
      ⟨2931, 2963, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_21 :
    pcp083_odBoxOk 3
      ⟨2963, 2995, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_22 :
    pcp083_odBoxOk 3
      ⟨2995, 3027, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_23 :
    pcp083_odBoxOk 3
      ⟨3027, 3059, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_24 :
    pcp083_odBoxOk 3
      ⟨3059, 3091, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_25 :
    pcp083_odBoxOk 3
      ⟨3091, 3123, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_26 :
    pcp083_odBoxOk 3
      ⟨3123, 3155, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_27 :
    pcp083_odBoxOk 3
      ⟨3155, 3187, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_28 :
    pcp083_odBoxOk 3
      ⟨3187, 3219, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_29 :
    pcp083_odBoxOk 3
      ⟨3219, 3251, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_30 :
    pcp083_odBoxOk 3
      ⟨3251, 3283, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_31 :
    pcp083_odBoxOk 3
      ⟨3283, 3315, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_32 :
    pcp083_odBoxOk 3
      ⟨3315, 3347, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_33 :
    pcp083_odBoxOk 3
      ⟨3347, 3379, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_34 :
    pcp083_odBoxOk 3
      ⟨3379, 3411, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_35 :
    pcp083_odBoxOk 3
      ⟨3411, 3443, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_36 :
    pcp083_odBoxOk 3
      ⟨3443, 3475, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_37 :
    pcp083_odBoxOk 3
      ⟨3475, 3507, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_38 :
    pcp083_odBoxOk 3
      ⟨3507, 3539, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_39 :
    pcp083_odBoxOk 3
      ⟨3539, 3571, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_40 :
    pcp083_odBoxOk 3
      ⟨3571, 3603, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_41 :
    pcp083_odBoxOk 3
      ⟨3603, 3635, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_42 :
    pcp083_odBoxOk 3
      ⟨3635, 3667, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_43 :
    pcp083_odBoxOk 3
      ⟨3667, 3699, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_44 :
    pcp083_odBoxOk 3
      ⟨3699, 3731, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_45 :
    pcp083_odBoxOk 3
      ⟨3731, 3763, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_46 :
    pcp083_odBoxOk 3
      ⟨3763, 3795, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_47 :
    pcp083_odBoxOk 3
      ⟨3795, 3827, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_48 :
    pcp083_odBoxOk 3
      ⟨3827, 3859, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_49 :
    pcp083_odBoxOk 3
      ⟨3859, 3891, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_50 :
    pcp083_odBoxOk 3
      ⟨3891, 3923, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_51 :
    pcp083_odBoxOk 3
      ⟨3923, 3955, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_52 :
    pcp083_odBoxOk 3
      ⟨3955, 3987, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_53 :
    pcp083_odBoxOk 3
      ⟨3987, 4019, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_54 :
    pcp083_odBoxOk 3
      ⟨4019, 4051, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_55 :
    pcp083_odBoxOk 3
      ⟨4051, 4083, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_56 :
    pcp083_odBoxOk 3
      ⟨4083, 4115, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_57 :
    pcp083_odBoxOk 3
      ⟨4115, 4147, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_58 :
    pcp083_odBoxOk 3
      ⟨4147, 4179, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_59 :
    pcp083_odBoxOk 3
      ⟨4179, 4211, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_60 :
    pcp083_odBoxOk 3
      ⟨4211, 4243, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_61 :
    pcp083_odBoxOk 3
      ⟨4243, 4275, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_62 :
    pcp083_odBoxOk 3
      ⟨4275, 4307, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_63 :
    pcp083_odBoxOk 3
      ⟨4307, 4339, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_64 :
    pcp083_odBoxOk 3
      ⟨4339, 4371, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_65 :
    pcp083_odBoxOk 3
      ⟨4371, 4403, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_66 :
    pcp083_odBoxOk 3
      ⟨4403, 4435, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_67 :
    pcp083_odBoxOk 3
      ⟨4435, 4499, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_68 :
    pcp083_odBoxOk 3
      ⟨4499, 4563, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_69 :
    pcp083_odBoxOk 3
      ⟨4563, 4627, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_70 :
    pcp083_odBoxOk 3
      ⟨4627, 4691, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_71 :
    pcp083_odBoxOk 3
      ⟨4691, 4755, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_72 :
    pcp083_odBoxOk 3
      ⟨4755, 4819, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_73 :
    pcp083_odBoxOk 3
      ⟨4819, 4883, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_74 :
    pcp083_odBoxOk 3
      ⟨4883, 4947, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_75 :
    pcp083_odBoxOk 3
      ⟨4947, 5011, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_76 :
    pcp083_odBoxOk 3
      ⟨5011, 5075, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_77 :
    pcp083_odBoxOk 3
      ⟨5075, 5139, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_78 :
    pcp083_odBoxOk 3
      ⟨5139, 5203, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_79 :
    pcp083_odBoxOk 3
      ⟨5203, 5267, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_80 :
    pcp083_odBoxOk 3
      ⟨5267, 5331, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_81 :
    pcp083_odBoxOk 3
      ⟨5331, 5459, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_82 :
    pcp083_odBoxOk 3
      ⟨5459, 5587, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_83 :
    pcp083_odBoxOk 3
      ⟨5587, 5715, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_84 :
    pcp083_odBoxOk 3
      ⟨5715, 5843, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_85 :
    pcp083_odBoxOk 3
      ⟨5843, 5971, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_86 :
    pcp083_odBoxOk 3
      ⟨5971, 6099, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_87 :
    pcp083_odBoxOk 3
      ⟨6099, 6227, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_88 :
    pcp083_odBoxOk 3
      ⟨6227, 6355, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_89 :
    pcp083_odBoxOk 3
      ⟨6355, 6483, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_90 :
    pcp083_odBoxOk 3
      ⟨6483, 6611, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_91 :
    pcp083_odBoxOk 3
      ⟨6611, 6739, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_92 :
    pcp083_odBoxOk 3
      ⟨6739, 6867, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_93 :
    pcp083_odBoxOk 3
      ⟨6867, 6995, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_94 :
    pcp083_odBoxOk 3
      ⟨6995, 7251, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_95 :
    pcp083_odBoxOk 3
      ⟨7251, 7507, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_96 :
    pcp083_odBoxOk 3
      ⟨7507, 7763, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_97 :
    pcp083_odBoxOk 3
      ⟨7763, 8019, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_98 :
    pcp083_odBoxOk 3
      ⟨8019, 8275, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_99 :
    pcp083_odBoxOk 3
      ⟨8275, 8531, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_100 :
    pcp083_odBoxOk 3
      ⟨8531, 8787, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_101 :
    pcp083_odBoxOk 3
      ⟨8787, 9043, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_102 :
    pcp083_odBoxOk 3
      ⟨9043, 9299, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_103 :
    pcp083_odBoxOk 3
      ⟨9299, 9555, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_104 :
    pcp083_odBoxOk 3
      ⟨9555, 9811, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_105 :
    pcp083_odBoxOk 3
      ⟨9811, 10067, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_106 :
    pcp083_odBoxOk 3
      ⟨10067, 10579, 512, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_107 :
    pcp083_odBoxOk 3
      ⟨10579, 11091, 512, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_108 :
    pcp083_odBoxOk 3
      ⟨11091, 11603, 512, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_109 :
    pcp083_odBoxOk 3
      ⟨11603, 12115, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_110 :
    pcp083_odBoxOk 3
      ⟨12115, 12627, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_111 :
    pcp083_odBoxOk 3
      ⟨12627, 13139, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_112 :
    pcp083_odBoxOk 3
      ⟨13139, 13651, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_113 :
    pcp083_odBoxOk 3
      ⟨13651, 14163, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_114 :
    pcp083_odBoxOk 3
      ⟨14163, 14675, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_115 :
    pcp083_odBoxOk 3
      ⟨14675, 15187, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_116 :
    pcp083_odBoxOk 3
      ⟨15187, 15699, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_117 :
    pcp083_odBoxOk 3
      ⟨15699, 16211, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_118 :
    pcp083_odBoxOk 3
      ⟨16211, 16723, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_119 :
    pcp083_odBoxOk 3
      ⟨16723, 17747, 512, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_120 :
    pcp083_odBoxOk 3
      ⟨17747, 18771, 512, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_121 :
    pcp083_odBoxOk 3
      ⟨18771, 19795, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_122 :
    pcp083_odBoxOk 3
      ⟨19795, 20819, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_123 :
    pcp083_odBoxOk 3
      ⟨20819, 21843, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_124 :
    pcp083_odBoxOk 3
      ⟨21843, 22867, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_125 :
    pcp083_odBoxOk 3
      ⟨45734, 47443, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od3_s1_126 :
    pcp083_odBoxOk 3
      ⟨47443, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp083_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨2525, 2527, 512, 50, 15, 1, false⟩, ⟨2527, 2531, 512, 44, 14, 1, false⟩,
   ⟨2531, 2539, 512, 44, 14, 1, false⟩, ⟨2539, 2547, 512, 44, 13, 1, false⟩,
   ⟨2547, 2563, 512, 44, 14, 2, false⟩, ⟨2563, 2579, 512, 43, 13, 1, false⟩,
   ⟨2579, 2595, 512, 43, 12, 1, false⟩, ⟨2595, 2611, 512, 43, 12, 1, false⟩,
   ⟨2611, 2627, 512, 43, 11, 1, false⟩, ⟨2627, 2643, 512, 43, 11, 1, false⟩,
   ⟨2643, 2659, 512, 43, 11, 1, false⟩, ⟨2659, 2675, 512, 43, 11, 1, false⟩,
   ⟨2675, 2707, 512, 43, 14, 1, false⟩, ⟨2707, 2739, 512, 43, 12, 1, false⟩,
   ⟨2739, 2771, 512, 43, 11, 1, false⟩, ⟨2771, 2803, 512, 43, 11, 1, false⟩,
   ⟨2803, 2835, 512, 43, 11, 1, false⟩, ⟨2835, 2867, 512, 43, 10, 1, false⟩,
   ⟨2867, 2899, 512, 43, 10, 1, false⟩, ⟨2899, 2931, 512, 43, 10, 1, false⟩,
   ⟨2931, 2963, 512, 43, 10, 1, false⟩, ⟨2963, 2995, 512, 43, 10, 1, false⟩,
   ⟨2995, 3027, 512, 43, 10, 1, false⟩, ⟨3027, 3059, 512, 43, 10, 1, false⟩,
   ⟨3059, 3091, 512, 43, 10, 1, false⟩, ⟨3091, 3123, 512, 42, 10, 1, false⟩,
   ⟨3123, 3155, 512, 42, 9, 1, false⟩, ⟨3155, 3187, 512, 42, 9, 1, false⟩,
   ⟨3187, 3219, 512, 42, 9, 1, false⟩, ⟨3219, 3251, 512, 42, 9, 1, false⟩,
   ⟨3251, 3283, 512, 42, 9, 1, false⟩, ⟨3283, 3315, 512, 42, 9, 1, false⟩,
   ⟨3315, 3347, 512, 42, 9, 1, false⟩, ⟨3347, 3379, 512, 42, 9, 1, false⟩,
   ⟨3379, 3411, 512, 42, 9, 1, false⟩, ⟨3411, 3443, 512, 42, 9, 1, false⟩,
   ⟨3443, 3475, 512, 42, 9, 1, false⟩, ⟨3475, 3507, 512, 42, 9, 1, false⟩,
   ⟨3507, 3539, 512, 42, 9, 1, false⟩, ⟨3539, 3571, 512, 42, 9, 1, false⟩,
   ⟨3571, 3603, 512, 42, 9, 1, false⟩, ⟨3603, 3635, 512, 41, 9, 1, false⟩,
   ⟨3635, 3667, 512, 41, 9, 1, false⟩, ⟨3667, 3699, 512, 41, 9, 1, false⟩,
   ⟨3699, 3731, 512, 41, 9, 1, false⟩, ⟨3731, 3763, 512, 41, 9, 1, false⟩,
   ⟨3763, 3795, 512, 41, 9, 1, false⟩, ⟨3795, 3827, 512, 41, 9, 1, false⟩,
   ⟨3827, 3859, 512, 41, 9, 1, false⟩, ⟨3859, 3891, 512, 41, 9, 1, false⟩,
   ⟨3891, 3923, 512, 41, 9, 1, false⟩, ⟨3923, 3955, 512, 41, 9, 1, false⟩,
   ⟨3955, 3987, 512, 41, 9, 1, false⟩, ⟨3987, 4019, 512, 41, 9, 1, false⟩,
   ⟨4019, 4051, 512, 41, 9, 1, false⟩, ⟨4051, 4083, 512, 41, 9, 1, false⟩,
   ⟨4083, 4115, 512, 41, 9, 1, false⟩, ⟨4115, 4147, 512, 40, 9, 1, false⟩,
   ⟨4147, 4179, 512, 40, 8, 1, false⟩, ⟨4179, 4211, 512, 40, 8, 1, false⟩]
def pcp083_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨4211, 4243, 512, 40, 8, 1, false⟩, ⟨4243, 4275, 512, 40, 8, 1, false⟩,
   ⟨4275, 4307, 512, 40, 8, 1, false⟩, ⟨4307, 4339, 512, 40, 8, 1, false⟩,
   ⟨4339, 4371, 512, 40, 8, 1, false⟩, ⟨4371, 4403, 512, 40, 8, 1, false⟩,
   ⟨4403, 4435, 512, 40, 8, 1, false⟩, ⟨4435, 4499, 512, 40, 10, 1, false⟩,
   ⟨4499, 4563, 512, 40, 9, 1, false⟩, ⟨4563, 4627, 512, 40, 9, 1, false⟩,
   ⟨4627, 4691, 512, 39, 8, 1, false⟩, ⟨4691, 4755, 512, 39, 8, 1, false⟩,
   ⟨4755, 4819, 512, 39, 7, 1, false⟩, ⟨4819, 4883, 512, 39, 7, 1, false⟩,
   ⟨4883, 4947, 512, 39, 7, 1, false⟩, ⟨4947, 5011, 512, 39, 7, 1, false⟩,
   ⟨5011, 5075, 512, 39, 7, 1, false⟩, ⟨5075, 5139, 512, 39, 7, 1, false⟩,
   ⟨5139, 5203, 512, 38, 7, 1, false⟩, ⟨5203, 5267, 512, 38, 6, 1, false⟩,
   ⟨5267, 5331, 512, 38, 6, 1, false⟩, ⟨5331, 5459, 512, 38, 10, 1, false⟩,
   ⟨5459, 5587, 512, 38, 8, 1, false⟩, ⟨5587, 5715, 512, 38, 7, 1, false⟩,
   ⟨5715, 5843, 512, 37, 7, 1, false⟩, ⟨5843, 5971, 512, 37, 6, 1, false⟩,
   ⟨5971, 6099, 512, 37, 6, 1, false⟩, ⟨6099, 6227, 512, 37, 6, 1, false⟩,
   ⟨6227, 6355, 512, 36, 6, 1, false⟩, ⟨6355, 6483, 512, 36, 5, 1, false⟩,
   ⟨6483, 6611, 512, 36, 5, 1, false⟩, ⟨6611, 6739, 512, 36, 5, 1, false⟩,
   ⟨6739, 6867, 512, 35, 5, 1, false⟩, ⟨6867, 6995, 512, 35, 5, 1, false⟩,
   ⟨6995, 7251, 512, 35, 8, 1, false⟩, ⟨7251, 7507, 512, 34, 7, 1, false⟩,
   ⟨7507, 7763, 512, 34, 6, 1, false⟩, ⟨7763, 8019, 512, 33, 6, 1, false⟩,
   ⟨8019, 8275, 512, 33, 5, 1, false⟩, ⟨8275, 8531, 512, 32, 5, 1, false⟩,
   ⟨8531, 8787, 512, 32, 5, 1, false⟩, ⟨8787, 9043, 512, 31, 5, 1, false⟩,
   ⟨9043, 9299, 512, 31, 5, 1, false⟩, ⟨9299, 9555, 512, 30, 5, 1, false⟩,
   ⟨9555, 9811, 512, 30, 6, 0, false⟩, ⟨9811, 10067, 512, 29, 5, 0, false⟩,
   ⟨10067, 10579, 512, 29, 8, 1, false⟩, ⟨10579, 11091, 512, 28, 6, 1, false⟩,
   ⟨11091, 11603, 512, 27, 6, 1, false⟩, ⟨11603, 12115, 512, 26, 6, 0, false⟩,
   ⟨12115, 12627, 512, 25, 5, 0, false⟩, ⟨12627, 13139, 512, 24, 5, 0, false⟩,
   ⟨13139, 13651, 512, 23, 5, 0, false⟩, ⟨13651, 14163, 512, 22, 5, 0, false⟩,
   ⟨14163, 14675, 512, 21, 4, 0, false⟩, ⟨14675, 15187, 512, 20, 4, 0, false⟩,
   ⟨15187, 15699, 512, 19, 4, 0, false⟩, ⟨15699, 16211, 512, 18, 4, 0, false⟩,
   ⟨16211, 16723, 512, 17, 4, 0, false⟩, ⟨16723, 17747, 512, 16, 6, 1, false⟩]
def pcp083_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨17747, 18771, 512, 14, 6, 0, false⟩, ⟨18771, 19795, 512, 12, 5, 0, false⟩,
   ⟨19795, 20819, 512, 10, 5, 0, false⟩, ⟨20819, 21843, 512, 8, 5, 0, false⟩,
   ⟨21843, 22867, 512, 6, 4, 0, false⟩, ⟨45734, 47443, 1024, 4, 4, 0, false⟩,
   ⟨47443, 49152, 1024, 2, 2, 0, false⟩]
def pcp083_od3_s1_boxes : List OddFastBox :=
  pcp083_od3_s1_boxes_c0 ++ pcp083_od3_s1_boxes_c1 ++ pcp083_od3_s1_boxes_c2
private theorem pcp083_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp083_pPos pcp083_pNeg pcp083_pPosCol pcp083_pNegCol
      1024 1027 2490 2510 2000 3 48 1 49152 1024
      4211 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp083_pPos pcp083_pNeg pcp083_pPosCol pcp083_pNegCol
      1024 1027 2490 2510 2000 3 48 1 49152 1024
      2525 512 (pcp083_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_59 <|
  hr
private theorem pcp083_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp083_pPos pcp083_pNeg pcp083_pPosCol pcp083_pNegCol
      1024 1027 2490 2510 2000 3 48 1 49152 1024
      17747 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp083_pPos pcp083_pNeg pcp083_pPosCol pcp083_pNegCol
      1024 1027 2490 2510 2000 3 48 1 49152 1024
      4211 512 (pcp083_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_119 <|
  hr
private theorem pcp083_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp083_pPos pcp083_pNeg pcp083_pPosCol pcp083_pNegCol
      1024 1027 2490 2510 2000 3 48 1 49152 1024
      17747 512 pcp083_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od3_s1_126 <|
  checkOddSegFast_nil (by decide)
theorem pcp083_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp083_pPos pcp083_pNeg pcp083_pPosCol pcp083_pNegCol
      1024 1027 2490 2510 2000 3 48 1 49152 1024
      2525 512 pcp083_od3_s1_boxes = true :=
  pcp083_od3_s1_ok_s0 <|
  pcp083_od3_s1_ok_s1 <|
  pcp083_od3_s1_ok_last

theorem pcp083_od3_s1 :
    OnRect 1024 1027 2490 2510 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp083_alpha 48 1 3
        2525 512 49152 1024) :=
  pcp083_oddSeg 3 2525 512 (by decide) 49152 1024 (by decide)
    pcp083_od3_s1_boxes rfl pcp083_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
