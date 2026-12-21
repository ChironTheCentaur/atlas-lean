/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP027Core

/-!
# Parent Odd Continuum Chunk 2 for `[1027/2000,103/200]x[2199/1600,69/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp027_od2_s0_0 :
    pcp027_odBoxOk 2
      ⟨96, 97, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od2_s0_1 :
    pcp027_odBoxOk 2
      ⟨97, 98, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od2_s0_2 :
    pcp027_odBoxOk 2
      ⟨98, 99, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od2_s0_3 :
    pcp027_odBoxOk 2
      ⟨99, 100, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od2_s0_4 :
    pcp027_odBoxOk 2
      ⟨100, 101, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od2_s0_5 :
    pcp027_odBoxOk 2
      ⟨202, 203, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od2_s0_6 :
    pcp027_odBoxOk 2
      ⟨203, 204, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od2_s0_7 :
    pcp027_odBoxOk 2
      ⟨204, 205, 64, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp027_od2_s0_8 :
    pcp027_odBoxOk 2
      ⟨410, 411, 128, 45, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp027_od2_s0_9 :
    pcp027_odBoxOk 2
      ⟨1644, 1645, 512, 51, 17, 4, true⟩ = true := by
  decide +kernel
def pcp027_od2_s0_boxes : List OddFastBox :=
  [⟨96, 97, 32, 45, 12, 1, true⟩, ⟨97, 98, 32, 45, 13, 1, true⟩, ⟨98, 99, 32, 45, 13, 1, true⟩,
   ⟨99, 100, 32, 45, 14, 1, true⟩, ⟨100, 101, 32, 45, 15, 1, true⟩,
   ⟨202, 203, 64, 45, 14, 1, true⟩, ⟨203, 204, 64, 45, 15, 1, true⟩,
   ⟨204, 205, 64, 45, 15, 4, true⟩, ⟨410, 411, 128, 45, 16, 4, true⟩,
   ⟨1644, 1645, 512, 51, 17, 4, true⟩]
theorem pcp027_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 2 48 1 1645 512 96 32 pcp027_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp027_od2_s0 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 2
        96 32 1645 512) :=
  pcp027_oddSeg 2 96 32 (by decide) 1645 512 (by decide)
    pcp027_od2_s0_boxes rfl pcp027_od2_s0_ok

theorem pcp027_od2_s1_0 :
    pcp027_odBoxOk 2
      ⟨2581, 2583, 512, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_1 :
    pcp027_odBoxOk 2
      ⟨2583, 2587, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_2 :
    pcp027_odBoxOk 2
      ⟨2587, 2595, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_3 :
    pcp027_odBoxOk 2
      ⟨2595, 2603, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_4 :
    pcp027_odBoxOk 2
      ⟨2603, 2611, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_5 :
    pcp027_odBoxOk 2
      ⟨2611, 2619, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_6 :
    pcp027_odBoxOk 2
      ⟨2619, 2627, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_7 :
    pcp027_odBoxOk 2
      ⟨2627, 2635, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_8 :
    pcp027_odBoxOk 2
      ⟨2635, 2643, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_9 :
    pcp027_odBoxOk 2
      ⟨2643, 2659, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_10 :
    pcp027_odBoxOk 2
      ⟨2659, 2675, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_11 :
    pcp027_odBoxOk 2
      ⟨2675, 2691, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_12 :
    pcp027_odBoxOk 2
      ⟨2691, 2707, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_13 :
    pcp027_odBoxOk 2
      ⟨2707, 2723, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_14 :
    pcp027_odBoxOk 2
      ⟨2723, 2739, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_15 :
    pcp027_odBoxOk 2
      ⟨2739, 2755, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_16 :
    pcp027_odBoxOk 2
      ⟨2755, 2771, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_17 :
    pcp027_odBoxOk 2
      ⟨2771, 2787, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_18 :
    pcp027_odBoxOk 2
      ⟨2787, 2803, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_19 :
    pcp027_odBoxOk 2
      ⟨2803, 2819, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_20 :
    pcp027_odBoxOk 2
      ⟨2819, 2835, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_21 :
    pcp027_odBoxOk 2
      ⟨2835, 2851, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_22 :
    pcp027_odBoxOk 2
      ⟨2851, 2867, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_23 :
    pcp027_odBoxOk 2
      ⟨2867, 2883, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_24 :
    pcp027_odBoxOk 2
      ⟨2883, 2899, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_25 :
    pcp027_odBoxOk 2
      ⟨2899, 2915, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_26 :
    pcp027_odBoxOk 2
      ⟨2915, 2931, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_27 :
    pcp027_odBoxOk 2
      ⟨2931, 2947, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_28 :
    pcp027_odBoxOk 2
      ⟨2947, 2963, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_29 :
    pcp027_odBoxOk 2
      ⟨2963, 2979, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_30 :
    pcp027_odBoxOk 2
      ⟨2979, 2995, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_31 :
    pcp027_odBoxOk 2
      ⟨2995, 3011, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_32 :
    pcp027_odBoxOk 2
      ⟨3011, 3027, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_33 :
    pcp027_odBoxOk 2
      ⟨3027, 3043, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_34 :
    pcp027_odBoxOk 2
      ⟨3043, 3059, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_35 :
    pcp027_odBoxOk 2
      ⟨3059, 3075, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_36 :
    pcp027_odBoxOk 2
      ⟨3075, 3091, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_37 :
    pcp027_odBoxOk 2
      ⟨3091, 3107, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_38 :
    pcp027_odBoxOk 2
      ⟨3107, 3123, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_39 :
    pcp027_odBoxOk 2
      ⟨3123, 3139, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_40 :
    pcp027_odBoxOk 2
      ⟨3139, 3155, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_41 :
    pcp027_odBoxOk 2
      ⟨3155, 3171, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_42 :
    pcp027_odBoxOk 2
      ⟨3171, 3187, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_43 :
    pcp027_odBoxOk 2
      ⟨3187, 3203, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_44 :
    pcp027_odBoxOk 2
      ⟨3203, 3219, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_45 :
    pcp027_odBoxOk 2
      ⟨3219, 3235, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_46 :
    pcp027_odBoxOk 2
      ⟨3235, 3251, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_47 :
    pcp027_odBoxOk 2
      ⟨3251, 3267, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_48 :
    pcp027_odBoxOk 2
      ⟨3267, 3283, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_49 :
    pcp027_odBoxOk 2
      ⟨3283, 3299, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_50 :
    pcp027_odBoxOk 2
      ⟨3299, 3315, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_51 :
    pcp027_odBoxOk 2
      ⟨3315, 3331, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_52 :
    pcp027_odBoxOk 2
      ⟨3331, 3347, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_53 :
    pcp027_odBoxOk 2
      ⟨3347, 3363, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_54 :
    pcp027_odBoxOk 2
      ⟨3363, 3379, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_55 :
    pcp027_odBoxOk 2
      ⟨3379, 3395, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_56 :
    pcp027_odBoxOk 2
      ⟨3395, 3411, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_57 :
    pcp027_odBoxOk 2
      ⟨3411, 3427, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_58 :
    pcp027_odBoxOk 2
      ⟨3427, 3443, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_59 :
    pcp027_odBoxOk 2
      ⟨3443, 3459, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_60 :
    pcp027_odBoxOk 2
      ⟨3459, 3475, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_61 :
    pcp027_odBoxOk 2
      ⟨3475, 3491, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_62 :
    pcp027_odBoxOk 2
      ⟨3491, 3507, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_63 :
    pcp027_odBoxOk 2
      ⟨3507, 3523, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_64 :
    pcp027_odBoxOk 2
      ⟨3523, 3539, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_65 :
    pcp027_odBoxOk 2
      ⟨3539, 3555, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_66 :
    pcp027_odBoxOk 2
      ⟨3555, 3571, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_67 :
    pcp027_odBoxOk 2
      ⟨3571, 3587, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_68 :
    pcp027_odBoxOk 2
      ⟨3587, 3603, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_69 :
    pcp027_odBoxOk 2
      ⟨3603, 3619, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_70 :
    pcp027_odBoxOk 2
      ⟨3619, 3635, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_71 :
    pcp027_odBoxOk 2
      ⟨3635, 3651, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_72 :
    pcp027_odBoxOk 2
      ⟨3651, 3667, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_73 :
    pcp027_odBoxOk 2
      ⟨3667, 3683, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_74 :
    pcp027_odBoxOk 2
      ⟨3683, 3699, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_75 :
    pcp027_odBoxOk 2
      ⟨3699, 3715, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_76 :
    pcp027_odBoxOk 2
      ⟨3715, 3731, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_77 :
    pcp027_odBoxOk 2
      ⟨3731, 3747, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_78 :
    pcp027_odBoxOk 2
      ⟨3747, 3763, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_79 :
    pcp027_odBoxOk 2
      ⟨3763, 3779, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_80 :
    pcp027_odBoxOk 2
      ⟨3779, 3795, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_81 :
    pcp027_odBoxOk 2
      ⟨3795, 3811, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_82 :
    pcp027_odBoxOk 2
      ⟨3811, 3827, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_83 :
    pcp027_odBoxOk 2
      ⟨3827, 3843, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_84 :
    pcp027_odBoxOk 2
      ⟨3843, 3859, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_85 :
    pcp027_odBoxOk 2
      ⟨3859, 3875, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_86 :
    pcp027_odBoxOk 2
      ⟨3875, 3891, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_87 :
    pcp027_odBoxOk 2
      ⟨3891, 3907, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_88 :
    pcp027_odBoxOk 2
      ⟨3907, 3923, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_89 :
    pcp027_odBoxOk 2
      ⟨3923, 3955, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_90 :
    pcp027_odBoxOk 2
      ⟨3955, 3987, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_91 :
    pcp027_odBoxOk 2
      ⟨3987, 4019, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_92 :
    pcp027_odBoxOk 2
      ⟨4019, 4051, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_93 :
    pcp027_odBoxOk 2
      ⟨4051, 4083, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_94 :
    pcp027_odBoxOk 2
      ⟨4083, 4115, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_95 :
    pcp027_odBoxOk 2
      ⟨4115, 4147, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_96 :
    pcp027_odBoxOk 2
      ⟨4147, 4179, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_97 :
    pcp027_odBoxOk 2
      ⟨4179, 4211, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_98 :
    pcp027_odBoxOk 2
      ⟨4211, 4243, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_99 :
    pcp027_odBoxOk 2
      ⟨4243, 4275, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_100 :
    pcp027_odBoxOk 2
      ⟨4275, 4307, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_101 :
    pcp027_odBoxOk 2
      ⟨4307, 4339, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_102 :
    pcp027_odBoxOk 2
      ⟨4339, 4371, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_103 :
    pcp027_odBoxOk 2
      ⟨4371, 4403, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_104 :
    pcp027_odBoxOk 2
      ⟨4403, 4435, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_105 :
    pcp027_odBoxOk 2
      ⟨4435, 4499, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_106 :
    pcp027_odBoxOk 2
      ⟨4499, 4563, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_107 :
    pcp027_odBoxOk 2
      ⟨4563, 4627, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_108 :
    pcp027_odBoxOk 2
      ⟨4627, 4691, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_109 :
    pcp027_odBoxOk 2
      ⟨4691, 4755, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_110 :
    pcp027_odBoxOk 2
      ⟨4755, 4819, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_111 :
    pcp027_odBoxOk 2
      ⟨4819, 4883, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_112 :
    pcp027_odBoxOk 2
      ⟨4883, 4947, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_113 :
    pcp027_odBoxOk 2
      ⟨4947, 5011, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_114 :
    pcp027_odBoxOk 2
      ⟨5011, 5075, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_115 :
    pcp027_odBoxOk 2
      ⟨5075, 5139, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_116 :
    pcp027_odBoxOk 2
      ⟨5139, 5203, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_117 :
    pcp027_odBoxOk 2
      ⟨5203, 5267, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_118 :
    pcp027_odBoxOk 2
      ⟨5267, 5331, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_119 :
    pcp027_odBoxOk 2
      ⟨5331, 5459, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_120 :
    pcp027_odBoxOk 2
      ⟨5459, 5587, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_121 :
    pcp027_odBoxOk 2
      ⟨5587, 5715, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_122 :
    pcp027_odBoxOk 2
      ⟨5715, 5843, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_123 :
    pcp027_odBoxOk 2
      ⟨5843, 5971, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_124 :
    pcp027_odBoxOk 2
      ⟨5971, 6099, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_125 :
    pcp027_odBoxOk 2
      ⟨6099, 6227, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_126 :
    pcp027_odBoxOk 2
      ⟨6227, 6355, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_127 :
    pcp027_odBoxOk 2
      ⟨6355, 6483, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_128 :
    pcp027_odBoxOk 2
      ⟨6483, 6611, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_129 :
    pcp027_odBoxOk 2
      ⟨6611, 6739, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_130 :
    pcp027_odBoxOk 2
      ⟨6739, 6867, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_131 :
    pcp027_odBoxOk 2
      ⟨6867, 6995, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_132 :
    pcp027_odBoxOk 2
      ⟨6995, 7123, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_133 :
    pcp027_odBoxOk 2
      ⟨7123, 7379, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_134 :
    pcp027_odBoxOk 2
      ⟨7379, 7635, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_135 :
    pcp027_odBoxOk 2
      ⟨7635, 7891, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_136 :
    pcp027_odBoxOk 2
      ⟨7891, 8147, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_137 :
    pcp027_odBoxOk 2
      ⟨8147, 8403, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_138 :
    pcp027_odBoxOk 2
      ⟨8403, 8659, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_139 :
    pcp027_odBoxOk 2
      ⟨8659, 8915, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_140 :
    pcp027_odBoxOk 2
      ⟨8915, 9171, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_141 :
    pcp027_odBoxOk 2
      ⟨9171, 9427, 512, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_142 :
    pcp027_odBoxOk 2
      ⟨9427, 9683, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_143 :
    pcp027_odBoxOk 2
      ⟨9683, 9939, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_144 :
    pcp027_odBoxOk 2
      ⟨9939, 10195, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_145 :
    pcp027_odBoxOk 2
      ⟨10195, 10451, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_146 :
    pcp027_odBoxOk 2
      ⟨10451, 10707, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_147 :
    pcp027_odBoxOk 2
      ⟨10707, 11219, 512, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_148 :
    pcp027_odBoxOk 2
      ⟨11219, 11731, 512, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_149 :
    pcp027_odBoxOk 2
      ⟨11731, 12243, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_150 :
    pcp027_odBoxOk 2
      ⟨12243, 12755, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_151 :
    pcp027_odBoxOk 2
      ⟨12755, 13267, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_152 :
    pcp027_odBoxOk 2
      ⟨13267, 13779, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_153 :
    pcp027_odBoxOk 2
      ⟨13779, 14291, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_154 :
    pcp027_odBoxOk 2
      ⟨14291, 14803, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_155 :
    pcp027_odBoxOk 2
      ⟨14803, 15315, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_156 :
    pcp027_odBoxOk 2
      ⟨15315, 15827, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_157 :
    pcp027_odBoxOk 2
      ⟨15827, 16339, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_158 :
    pcp027_odBoxOk 2
      ⟨16339, 16851, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_159 :
    pcp027_odBoxOk 2
      ⟨16851, 17363, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_160 :
    pcp027_odBoxOk 2
      ⟨17363, 17875, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_161 :
    pcp027_odBoxOk 2
      ⟨17875, 18899, 512, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_162 :
    pcp027_odBoxOk 2
      ⟨18899, 19923, 512, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_163 :
    pcp027_odBoxOk 2
      ⟨19923, 20947, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_164 :
    pcp027_odBoxOk 2
      ⟨20947, 21971, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_165 :
    pcp027_odBoxOk 2
      ⟨21971, 22995, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_166 :
    pcp027_odBoxOk 2
      ⟨45990, 47571, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od2_s1_167 :
    pcp027_odBoxOk 2
      ⟨47571, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp027_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨2581, 2583, 512, 49, 14, 1, false⟩, ⟨2583, 2587, 512, 43, 14, 1, false⟩,
   ⟨2587, 2595, 512, 43, 15, 1, false⟩, ⟨2595, 2603, 512, 43, 14, 1, false⟩,
   ⟨2603, 2611, 512, 43, 13, 1, false⟩, ⟨2611, 2619, 512, 43, 13, 1, false⟩,
   ⟨2619, 2627, 512, 43, 13, 1, false⟩, ⟨2627, 2635, 512, 43, 13, 1, false⟩,
   ⟨2635, 2643, 512, 43, 12, 1, false⟩, ⟨2643, 2659, 512, 43, 15, 1, false⟩,
   ⟨2659, 2675, 512, 43, 13, 1, false⟩, ⟨2675, 2691, 512, 43, 13, 1, false⟩,
   ⟨2691, 2707, 512, 43, 13, 1, false⟩, ⟨2707, 2723, 512, 43, 12, 1, false⟩,
   ⟨2723, 2739, 512, 43, 12, 1, false⟩, ⟨2739, 2755, 512, 43, 12, 1, false⟩,
   ⟨2755, 2771, 512, 43, 11, 1, false⟩, ⟨2771, 2787, 512, 43, 11, 1, false⟩,
   ⟨2787, 2803, 512, 43, 11, 1, false⟩, ⟨2803, 2819, 512, 43, 11, 1, false⟩,
   ⟨2819, 2835, 512, 43, 11, 1, false⟩, ⟨2835, 2851, 512, 43, 11, 1, false⟩,
   ⟨2851, 2867, 512, 43, 11, 1, false⟩, ⟨2867, 2883, 512, 43, 11, 1, false⟩,
   ⟨2883, 2899, 512, 43, 11, 1, false⟩, ⟨2899, 2915, 512, 43, 11, 1, false⟩,
   ⟨2915, 2931, 512, 43, 11, 1, false⟩, ⟨2931, 2947, 512, 43, 11, 1, false⟩,
   ⟨2947, 2963, 512, 43, 11, 1, false⟩, ⟨2963, 2979, 512, 43, 11, 1, false⟩,
   ⟨2979, 2995, 512, 43, 11, 1, false⟩, ⟨2995, 3011, 512, 43, 11, 1, false⟩,
   ⟨3011, 3027, 512, 43, 11, 1, false⟩, ⟨3027, 3043, 512, 43, 11, 1, false⟩,
   ⟨3043, 3059, 512, 43, 11, 1, false⟩, ⟨3059, 3075, 512, 43, 11, 1, false⟩,
   ⟨3075, 3091, 512, 42, 10, 1, false⟩, ⟨3091, 3107, 512, 42, 10, 1, false⟩,
   ⟨3107, 3123, 512, 42, 10, 1, false⟩, ⟨3123, 3139, 512, 42, 10, 1, false⟩,
   ⟨3139, 3155, 512, 42, 10, 1, false⟩, ⟨3155, 3171, 512, 42, 10, 1, false⟩,
   ⟨3171, 3187, 512, 42, 10, 1, false⟩, ⟨3187, 3203, 512, 42, 10, 1, false⟩,
   ⟨3203, 3219, 512, 42, 10, 1, false⟩, ⟨3219, 3235, 512, 42, 10, 1, false⟩,
   ⟨3235, 3251, 512, 42, 10, 1, false⟩, ⟨3251, 3267, 512, 42, 10, 1, false⟩,
   ⟨3267, 3283, 512, 42, 10, 1, false⟩, ⟨3283, 3299, 512, 42, 10, 1, false⟩,
   ⟨3299, 3315, 512, 42, 10, 1, false⟩, ⟨3315, 3331, 512, 42, 10, 1, false⟩,
   ⟨3331, 3347, 512, 42, 10, 1, false⟩, ⟨3347, 3363, 512, 42, 10, 1, false⟩,
   ⟨3363, 3379, 512, 42, 10, 1, false⟩, ⟨3379, 3395, 512, 42, 10, 1, false⟩,
   ⟨3395, 3411, 512, 42, 10, 1, false⟩, ⟨3411, 3427, 512, 42, 10, 1, false⟩,
   ⟨3427, 3443, 512, 42, 10, 1, false⟩, ⟨3443, 3459, 512, 42, 10, 1, false⟩]
def pcp027_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨3459, 3475, 512, 42, 10, 1, false⟩, ⟨3475, 3491, 512, 42, 10, 1, false⟩,
   ⟨3491, 3507, 512, 42, 10, 1, false⟩, ⟨3507, 3523, 512, 42, 10, 1, false⟩,
   ⟨3523, 3539, 512, 42, 10, 1, false⟩, ⟨3539, 3555, 512, 42, 10, 1, false⟩,
   ⟨3555, 3571, 512, 42, 10, 1, false⟩, ⟨3571, 3587, 512, 42, 10, 1, false⟩,
   ⟨3587, 3603, 512, 41, 10, 1, false⟩, ⟨3603, 3619, 512, 41, 10, 1, false⟩,
   ⟨3619, 3635, 512, 41, 10, 1, false⟩, ⟨3635, 3651, 512, 41, 10, 1, false⟩,
   ⟨3651, 3667, 512, 41, 10, 1, false⟩, ⟨3667, 3683, 512, 41, 10, 1, false⟩,
   ⟨3683, 3699, 512, 41, 10, 1, false⟩, ⟨3699, 3715, 512, 41, 10, 1, false⟩,
   ⟨3715, 3731, 512, 41, 10, 1, false⟩, ⟨3731, 3747, 512, 41, 10, 1, false⟩,
   ⟨3747, 3763, 512, 41, 10, 1, false⟩, ⟨3763, 3779, 512, 41, 10, 1, false⟩,
   ⟨3779, 3795, 512, 41, 10, 1, false⟩, ⟨3795, 3811, 512, 41, 10, 1, false⟩,
   ⟨3811, 3827, 512, 41, 9, 1, false⟩, ⟨3827, 3843, 512, 41, 9, 1, false⟩,
   ⟨3843, 3859, 512, 41, 9, 1, false⟩, ⟨3859, 3875, 512, 41, 9, 1, false⟩,
   ⟨3875, 3891, 512, 41, 9, 1, false⟩, ⟨3891, 3907, 512, 41, 9, 1, false⟩,
   ⟨3907, 3923, 512, 41, 9, 1, false⟩, ⟨3923, 3955, 512, 41, 12, 1, false⟩,
   ⟨3955, 3987, 512, 41, 11, 1, false⟩, ⟨3987, 4019, 512, 41, 10, 1, false⟩,
   ⟨4019, 4051, 512, 41, 10, 1, false⟩, ⟨4051, 4083, 512, 41, 9, 1, false⟩,
   ⟨4083, 4115, 512, 41, 9, 1, false⟩, ⟨4115, 4147, 512, 40, 9, 1, false⟩,
   ⟨4147, 4179, 512, 40, 9, 1, false⟩, ⟨4179, 4211, 512, 40, 9, 1, false⟩,
   ⟨4211, 4243, 512, 40, 8, 1, false⟩, ⟨4243, 4275, 512, 40, 8, 1, false⟩,
   ⟨4275, 4307, 512, 40, 8, 1, false⟩, ⟨4307, 4339, 512, 40, 8, 1, false⟩,
   ⟨4339, 4371, 512, 40, 7, 1, false⟩, ⟨4371, 4403, 512, 40, 7, 1, false⟩,
   ⟨4403, 4435, 512, 40, 7, 1, false⟩, ⟨4435, 4499, 512, 40, 10, 1, false⟩,
   ⟨4499, 4563, 512, 40, 9, 1, false⟩, ⟨4563, 4627, 512, 40, 8, 1, false⟩,
   ⟨4627, 4691, 512, 39, 8, 1, false⟩, ⟨4691, 4755, 512, 39, 7, 1, false⟩,
   ⟨4755, 4819, 512, 39, 7, 1, false⟩, ⟨4819, 4883, 512, 39, 7, 1, false⟩,
   ⟨4883, 4947, 512, 39, 7, 1, false⟩, ⟨4947, 5011, 512, 39, 7, 1, false⟩,
   ⟨5011, 5075, 512, 39, 7, 1, false⟩, ⟨5075, 5139, 512, 39, 7, 1, false⟩,
   ⟨5139, 5203, 512, 38, 6, 1, false⟩, ⟨5203, 5267, 512, 38, 6, 1, false⟩,
   ⟨5267, 5331, 512, 38, 6, 1, false⟩, ⟨5331, 5459, 512, 38, 9, 1, false⟩]
def pcp027_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨5459, 5587, 512, 38, 7, 1, false⟩, ⟨5587, 5715, 512, 38, 7, 1, false⟩,
   ⟨5715, 5843, 512, 37, 7, 1, false⟩, ⟨5843, 5971, 512, 37, 6, 1, false⟩,
   ⟨5971, 6099, 512, 37, 6, 1, false⟩, ⟨6099, 6227, 512, 37, 5, 1, false⟩,
   ⟨6227, 6355, 512, 36, 5, 1, false⟩, ⟨6355, 6483, 512, 36, 5, 1, false⟩,
   ⟨6483, 6611, 512, 36, 5, 1, false⟩, ⟨6611, 6739, 512, 36, 5, 1, false⟩,
   ⟨6739, 6867, 512, 35, 5, 1, false⟩, ⟨6867, 6995, 512, 35, 5, 1, false⟩,
   ⟨6995, 7123, 512, 35, 5, 1, false⟩, ⟨7123, 7379, 512, 35, 7, 1, false⟩,
   ⟨7379, 7635, 512, 34, 6, 1, false⟩, ⟨7635, 7891, 512, 34, 6, 1, false⟩,
   ⟨7891, 8147, 512, 33, 5, 1, false⟩, ⟨8147, 8403, 512, 33, 5, 1, false⟩,
   ⟨8403, 8659, 512, 32, 5, 1, false⟩, ⟨8659, 8915, 512, 32, 5, 1, false⟩,
   ⟨8915, 9171, 512, 31, 5, 1, false⟩, ⟨9171, 9427, 512, 31, 7, 0, false⟩,
   ⟨9427, 9683, 512, 30, 5, 0, false⟩, ⟨9683, 9939, 512, 30, 5, 0, false⟩,
   ⟨9939, 10195, 512, 29, 5, 0, false⟩, ⟨10195, 10451, 512, 29, 5, 0, false⟩,
   ⟨10451, 10707, 512, 28, 5, 0, false⟩, ⟨10707, 11219, 512, 28, 7, 1, false⟩,
   ⟨11219, 11731, 512, 27, 6, 1, false⟩, ⟨11731, 12243, 512, 26, 6, 0, false⟩,
   ⟨12243, 12755, 512, 25, 5, 0, false⟩, ⟨12755, 13267, 512, 24, 5, 0, false⟩,
   ⟨13267, 13779, 512, 23, 5, 0, false⟩, ⟨13779, 14291, 512, 22, 5, 0, false⟩,
   ⟨14291, 14803, 512, 21, 5, 0, false⟩, ⟨14803, 15315, 512, 20, 4, 0, false⟩,
   ⟨15315, 15827, 512, 19, 4, 0, false⟩, ⟨15827, 16339, 512, 18, 4, 0, false⟩,
   ⟨16339, 16851, 512, 17, 4, 0, false⟩, ⟨16851, 17363, 512, 16, 4, 0, false⟩,
   ⟨17363, 17875, 512, 15, 4, 0, false⟩, ⟨17875, 18899, 512, 14, 7, 1, false⟩,
   ⟨18899, 19923, 512, 12, 6, 0, false⟩, ⟨19923, 20947, 512, 10, 5, 0, false⟩,
   ⟨20947, 21971, 512, 8, 5, 0, false⟩, ⟨21971, 22995, 512, 6, 5, 0, false⟩,
   ⟨45990, 47571, 1024, 4, 3, 0, false⟩, ⟨47571, 49152, 1024, 2, 2, 0, false⟩]
def pcp027_od2_s1_boxes : List OddFastBox :=
  pcp027_od2_s1_boxes_c0 ++ pcp027_od2_s1_boxes_c1 ++ pcp027_od2_s1_boxes_c2
private theorem pcp027_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 2 48 1 49152 1024
      3459 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 2 48 1 49152 1024
      2581 512 (pcp027_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_59 <|
  hr
private theorem pcp027_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 2 48 1 49152 1024
      5459 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 2 48 1 49152 1024
      3459 512 (pcp027_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_119 <|
  hr
private theorem pcp027_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 2 48 1 49152 1024
      5459 512 pcp027_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_155 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_156 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_157 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_158 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_159 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_160 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_161 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_162 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_163 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_164 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_165 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_166 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od2_s1_167 <|
  checkOddSegFast_nil (by decide)
theorem pcp027_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 2 48 1 49152 1024
      2581 512 pcp027_od2_s1_boxes = true :=
  pcp027_od2_s1_ok_s0 <|
  pcp027_od2_s1_ok_s1 <|
  pcp027_od2_s1_ok_last

theorem pcp027_od2_s1 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 2
        2581 512 49152 1024) :=
  pcp027_oddSeg 2 2581 512 (by decide) 49152 1024 (by decide)
    pcp027_od2_s1_boxes rfl pcp027_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
