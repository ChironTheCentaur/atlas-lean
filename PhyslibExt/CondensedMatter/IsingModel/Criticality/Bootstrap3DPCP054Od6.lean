/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP054Core

/-!
# Parent Odd Continuum Chunk 6 for `[1027/2000,103/200]x[133/100,267/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp054_od6_s0_0 :
    pcp054_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od6_s0_1 :
    pcp054_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od6_s0_2 :
    pcp054_odBoxOk 6
      ⟨114, 115, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od6_s0_3 :
    pcp054_odBoxOk 6
      ⟨115, 116, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od6_s0_4 :
    pcp054_odBoxOk 6
      ⟨232, 233, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od6_s0_5 :
    pcp054_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od6_s0_6 :
    pcp054_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od6_s0_7 :
    pcp054_odBoxOk 6
      ⟨235, 236, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od6_s0_8 :
    pcp054_odBoxOk 6
      ⟨236, 237, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od6_s0_9 :
    pcp054_odBoxOk 6
      ⟨474, 475, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od6_s0_10 :
    pcp054_odBoxOk 6
      ⟨475, 476, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od6_s0_11 :
    pcp054_odBoxOk 6
      ⟨952, 953, 128, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od6_s0_12 :
    pcp054_odBoxOk 6
      ⟨953, 954, 128, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od6_s0_13 :
    pcp054_odBoxOk 6
      ⟨954, 955, 128, 41, 18, 4, true⟩ = true := by
  decide +kernel
theorem pcp054_od6_s0_14 :
    pcp054_odBoxOk 6
      ⟨3820, 3821, 512, 47, 15, 5, true⟩ = true := by
  decide +kernel
def pcp054_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 9, 1, true⟩, ⟨113, 114, 16, 41, 9, 1, true⟩,
   ⟨114, 115, 16, 41, 10, 1, true⟩, ⟨115, 116, 16, 41, 11, 1, true⟩,
   ⟨232, 233, 32, 41, 10, 1, true⟩, ⟨233, 234, 32, 41, 10, 1, true⟩,
   ⟨234, 235, 32, 41, 10, 1, true⟩, ⟨235, 236, 32, 41, 11, 1, true⟩,
   ⟨236, 237, 32, 41, 13, 1, true⟩, ⟨474, 475, 64, 41, 12, 1, true⟩,
   ⟨475, 476, 64, 41, 13, 1, true⟩, ⟨952, 953, 128, 41, 12, 1, true⟩,
   ⟨953, 954, 128, 41, 13, 1, true⟩, ⟨954, 955, 128, 41, 18, 4, true⟩,
   ⟨3820, 3821, 512, 47, 15, 5, true⟩]
theorem pcp054_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 6 48 1 3821 512 112 16 pcp054_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp054_od6_s0 :
    OnRect 1027 1030 2660 2670 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp054_alpha 48 1 6
        112 16 3821 512) :=
  pcp054_oddSeg 6 112 16 (by decide) 3821 512 (by decide)
    pcp054_od6_s0_boxes rfl pcp054_od6_s0_ok

theorem pcp054_od6_s1_0 :
    pcp054_odBoxOk 6
      ⟨3853, 3855, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_1 :
    pcp054_odBoxOk 6
      ⟨3855, 3859, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_2 :
    pcp054_odBoxOk 6
      ⟨3859, 3867, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_3 :
    pcp054_odBoxOk 6
      ⟨3867, 3875, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_4 :
    pcp054_odBoxOk 6
      ⟨3875, 3883, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_5 :
    pcp054_odBoxOk 6
      ⟨3883, 3899, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_6 :
    pcp054_odBoxOk 6
      ⟨3899, 3915, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_7 :
    pcp054_odBoxOk 6
      ⟨3915, 3931, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_8 :
    pcp054_odBoxOk 6
      ⟨3931, 3947, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_9 :
    pcp054_odBoxOk 6
      ⟨3947, 3963, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_10 :
    pcp054_odBoxOk 6
      ⟨3963, 3995, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_11 :
    pcp054_odBoxOk 6
      ⟨3995, 4027, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_12 :
    pcp054_odBoxOk 6
      ⟨4027, 4059, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_13 :
    pcp054_odBoxOk 6
      ⟨4059, 4091, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_14 :
    pcp054_odBoxOk 6
      ⟨4091, 4123, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_15 :
    pcp054_odBoxOk 6
      ⟨4123, 4155, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_16 :
    pcp054_odBoxOk 6
      ⟨4155, 4187, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_17 :
    pcp054_odBoxOk 6
      ⟨4187, 4219, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_18 :
    pcp054_odBoxOk 6
      ⟨4219, 4283, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_19 :
    pcp054_odBoxOk 6
      ⟨4283, 4347, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_20 :
    pcp054_odBoxOk 6
      ⟨4347, 4411, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_21 :
    pcp054_odBoxOk 6
      ⟨4411, 4475, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_22 :
    pcp054_odBoxOk 6
      ⟨4475, 4539, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_23 :
    pcp054_odBoxOk 6
      ⟨4539, 4603, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_24 :
    pcp054_odBoxOk 6
      ⟨4603, 4667, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_25 :
    pcp054_odBoxOk 6
      ⟨4667, 4731, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_26 :
    pcp054_odBoxOk 6
      ⟨4731, 4795, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_27 :
    pcp054_odBoxOk 6
      ⟨4795, 4859, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_28 :
    pcp054_odBoxOk 6
      ⟨4859, 4923, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_29 :
    pcp054_odBoxOk 6
      ⟨4923, 4987, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_30 :
    pcp054_odBoxOk 6
      ⟨4987, 5051, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_31 :
    pcp054_odBoxOk 6
      ⟨5051, 5115, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_32 :
    pcp054_odBoxOk 6
      ⟨5115, 5179, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_33 :
    pcp054_odBoxOk 6
      ⟨5179, 5243, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_34 :
    pcp054_odBoxOk 6
      ⟨5243, 5307, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_35 :
    pcp054_odBoxOk 6
      ⟨5307, 5371, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_36 :
    pcp054_odBoxOk 6
      ⟨5371, 5435, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_37 :
    pcp054_odBoxOk 6
      ⟨5435, 5499, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_38 :
    pcp054_odBoxOk 6
      ⟨5499, 5563, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_39 :
    pcp054_odBoxOk 6
      ⟨5563, 5627, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_40 :
    pcp054_odBoxOk 6
      ⟨5627, 5691, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_41 :
    pcp054_odBoxOk 6
      ⟨5691, 5755, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_42 :
    pcp054_odBoxOk 6
      ⟨5755, 5819, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_43 :
    pcp054_odBoxOk 6
      ⟨5819, 5883, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_44 :
    pcp054_odBoxOk 6
      ⟨5883, 5947, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_45 :
    pcp054_odBoxOk 6
      ⟨5947, 6011, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_46 :
    pcp054_odBoxOk 6
      ⟨6011, 6075, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_47 :
    pcp054_odBoxOk 6
      ⟨6075, 6139, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_48 :
    pcp054_odBoxOk 6
      ⟨6139, 6203, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_49 :
    pcp054_odBoxOk 6
      ⟨6203, 6267, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_50 :
    pcp054_odBoxOk 6
      ⟨6267, 6331, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_51 :
    pcp054_odBoxOk 6
      ⟨6331, 6395, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_52 :
    pcp054_odBoxOk 6
      ⟨6395, 6459, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_53 :
    pcp054_odBoxOk 6
      ⟨6459, 6523, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_54 :
    pcp054_odBoxOk 6
      ⟨6523, 6651, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_55 :
    pcp054_odBoxOk 6
      ⟨6651, 6779, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_56 :
    pcp054_odBoxOk 6
      ⟨6779, 6907, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_57 :
    pcp054_odBoxOk 6
      ⟨6907, 7035, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_58 :
    pcp054_odBoxOk 6
      ⟨7035, 7163, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_59 :
    pcp054_odBoxOk 6
      ⟨7163, 7291, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_60 :
    pcp054_odBoxOk 6
      ⟨7291, 7419, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_61 :
    pcp054_odBoxOk 6
      ⟨7419, 7547, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_62 :
    pcp054_odBoxOk 6
      ⟨7547, 7675, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_63 :
    pcp054_odBoxOk 6
      ⟨7675, 7803, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_64 :
    pcp054_odBoxOk 6
      ⟨7803, 7931, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_65 :
    pcp054_odBoxOk 6
      ⟨7931, 8059, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_66 :
    pcp054_odBoxOk 6
      ⟨8059, 8187, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_67 :
    pcp054_odBoxOk 6
      ⟨8187, 8315, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_68 :
    pcp054_odBoxOk 6
      ⟨8315, 8443, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_69 :
    pcp054_odBoxOk 6
      ⟨8443, 8699, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_70 :
    pcp054_odBoxOk 6
      ⟨8699, 8955, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_71 :
    pcp054_odBoxOk 6
      ⟨8955, 9211, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_72 :
    pcp054_odBoxOk 6
      ⟨9211, 9467, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_73 :
    pcp054_odBoxOk 6
      ⟨9467, 9723, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_74 :
    pcp054_odBoxOk 6
      ⟨9723, 9979, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_75 :
    pcp054_odBoxOk 6
      ⟨9979, 10235, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_76 :
    pcp054_odBoxOk 6
      ⟨10235, 10491, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_77 :
    pcp054_odBoxOk 6
      ⟨10491, 10747, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_78 :
    pcp054_odBoxOk 6
      ⟨10747, 11003, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_79 :
    pcp054_odBoxOk 6
      ⟨11003, 11259, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_80 :
    pcp054_odBoxOk 6
      ⟨11259, 11515, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_81 :
    pcp054_odBoxOk 6
      ⟨11515, 12027, 512, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_82 :
    pcp054_odBoxOk 6
      ⟨12027, 12539, 512, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_83 :
    pcp054_odBoxOk 6
      ⟨12539, 13051, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_84 :
    pcp054_odBoxOk 6
      ⟨13051, 13563, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_85 :
    pcp054_odBoxOk 6
      ⟨13563, 14075, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_86 :
    pcp054_odBoxOk 6
      ⟨14075, 14587, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_87 :
    pcp054_odBoxOk 6
      ⟨14587, 15099, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_88 :
    pcp054_odBoxOk 6
      ⟨15099, 15611, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_89 :
    pcp054_odBoxOk 6
      ⟨15611, 16123, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_90 :
    pcp054_odBoxOk 6
      ⟨16123, 16635, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_91 :
    pcp054_odBoxOk 6
      ⟨16635, 17147, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_92 :
    pcp054_odBoxOk 6
      ⟨17147, 17659, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_93 :
    pcp054_odBoxOk 6
      ⟨17659, 18683, 512, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_94 :
    pcp054_odBoxOk 6
      ⟨18683, 19707, 512, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_95 :
    pcp054_odBoxOk 6
      ⟨19707, 20731, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_96 :
    pcp054_odBoxOk 6
      ⟨20731, 21755, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_97 :
    pcp054_odBoxOk 6
      ⟨21755, 22779, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_98 :
    pcp054_odBoxOk 6
      ⟨45558, 47355, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od6_s1_99 :
    pcp054_odBoxOk 6
      ⟨47355, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp054_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨3853, 3855, 512, 47, 13, 1, false⟩, ⟨3855, 3859, 512, 41, 13, 1, false⟩,
   ⟨3859, 3867, 512, 41, 14, 1, false⟩, ⟨3867, 3875, 512, 41, 12, 1, false⟩,
   ⟨3875, 3883, 512, 41, 11, 1, false⟩, ⟨3883, 3899, 512, 41, 14, 1, false⟩,
   ⟨3899, 3915, 512, 41, 11, 1, false⟩, ⟨3915, 3931, 512, 41, 10, 1, false⟩,
   ⟨3931, 3947, 512, 41, 10, 1, false⟩, ⟨3947, 3963, 512, 41, 9, 1, false⟩,
   ⟨3963, 3995, 512, 41, 12, 1, false⟩, ⟨3995, 4027, 512, 41, 10, 1, false⟩,
   ⟨4027, 4059, 512, 41, 9, 1, false⟩, ⟨4059, 4091, 512, 41, 9, 1, false⟩,
   ⟨4091, 4123, 512, 41, 8, 1, false⟩, ⟨4123, 4155, 512, 40, 8, 1, false⟩,
   ⟨4155, 4187, 512, 40, 7, 1, false⟩, ⟨4187, 4219, 512, 40, 7, 1, false⟩,
   ⟨4219, 4283, 512, 40, 11, 1, false⟩, ⟨4283, 4347, 512, 40, 9, 1, false⟩,
   ⟨4347, 4411, 512, 40, 8, 1, false⟩, ⟨4411, 4475, 512, 40, 8, 1, false⟩,
   ⟨4475, 4539, 512, 40, 7, 1, false⟩, ⟨4539, 4603, 512, 40, 7, 1, false⟩,
   ⟨4603, 4667, 512, 40, 7, 1, false⟩, ⟨4667, 4731, 512, 39, 7, 1, false⟩,
   ⟨4731, 4795, 512, 39, 7, 1, false⟩, ⟨4795, 4859, 512, 39, 7, 1, false⟩,
   ⟨4859, 4923, 512, 39, 7, 1, false⟩, ⟨4923, 4987, 512, 39, 7, 1, false⟩,
   ⟨4987, 5051, 512, 39, 7, 1, false⟩, ⟨5051, 5115, 512, 39, 7, 1, false⟩,
   ⟨5115, 5179, 512, 39, 7, 1, false⟩, ⟨5179, 5243, 512, 38, 7, 1, false⟩,
   ⟨5243, 5307, 512, 38, 6, 1, false⟩, ⟨5307, 5371, 512, 38, 6, 1, false⟩,
   ⟨5371, 5435, 512, 38, 6, 1, false⟩, ⟨5435, 5499, 512, 38, 6, 1, false⟩,
   ⟨5499, 5563, 512, 38, 6, 1, false⟩, ⟨5563, 5627, 512, 38, 6, 1, false⟩,
   ⟨5627, 5691, 512, 38, 6, 1, false⟩, ⟨5691, 5755, 512, 37, 6, 1, false⟩,
   ⟨5755, 5819, 512, 37, 6, 1, false⟩, ⟨5819, 5883, 512, 37, 6, 1, false⟩,
   ⟨5883, 5947, 512, 37, 6, 1, false⟩, ⟨5947, 6011, 512, 37, 6, 1, false⟩,
   ⟨6011, 6075, 512, 37, 6, 1, false⟩, ⟨6075, 6139, 512, 37, 6, 1, false⟩,
   ⟨6139, 6203, 512, 37, 6, 1, false⟩, ⟨6203, 6267, 512, 36, 6, 1, false⟩,
   ⟨6267, 6331, 512, 36, 6, 1, false⟩, ⟨6331, 6395, 512, 36, 5, 1, false⟩,
   ⟨6395, 6459, 512, 36, 5, 1, false⟩, ⟨6459, 6523, 512, 36, 5, 1, false⟩,
   ⟨6523, 6651, 512, 36, 9, 1, false⟩, ⟨6651, 6779, 512, 36, 7, 1, false⟩,
   ⟨6779, 6907, 512, 35, 7, 1, false⟩, ⟨6907, 7035, 512, 35, 7, 1, false⟩,
   ⟨7035, 7163, 512, 35, 7, 1, false⟩, ⟨7163, 7291, 512, 35, 6, 1, false⟩]
def pcp054_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨7291, 7419, 512, 34, 6, 1, false⟩, ⟨7419, 7547, 512, 34, 5, 1, false⟩,
   ⟨7547, 7675, 512, 34, 5, 1, false⟩, ⟨7675, 7803, 512, 34, 5, 1, false⟩,
   ⟨7803, 7931, 512, 33, 5, 1, false⟩, ⟨7931, 8059, 512, 33, 5, 1, false⟩,
   ⟨8059, 8187, 512, 33, 5, 1, false⟩, ⟨8187, 8315, 512, 33, 5, 1, false⟩,
   ⟨8315, 8443, 512, 32, 5, 1, false⟩, ⟨8443, 8699, 512, 32, 7, 1, false⟩,
   ⟨8699, 8955, 512, 32, 6, 1, false⟩, ⟨8955, 9211, 512, 31, 6, 1, false⟩,
   ⟨9211, 9467, 512, 31, 5, 1, false⟩, ⟨9467, 9723, 512, 30, 5, 1, false⟩,
   ⟨9723, 9979, 512, 30, 5, 1, false⟩, ⟨9979, 10235, 512, 29, 5, 1, false⟩,
   ⟨10235, 10491, 512, 29, 5, 1, false⟩, ⟨10491, 10747, 512, 28, 6, 0, false⟩,
   ⟨10747, 11003, 512, 28, 5, 0, false⟩, ⟨11003, 11259, 512, 27, 5, 0, false⟩,
   ⟨11259, 11515, 512, 27, 5, 0, false⟩, ⟨11515, 12027, 512, 26, 7, 1, false⟩,
   ⟨12027, 12539, 512, 25, 6, 1, false⟩, ⟨12539, 13051, 512, 24, 6, 0, false⟩,
   ⟨13051, 13563, 512, 23, 5, 0, false⟩, ⟨13563, 14075, 512, 22, 5, 0, false⟩,
   ⟨14075, 14587, 512, 21, 5, 0, false⟩, ⟨14587, 15099, 512, 20, 5, 0, false⟩,
   ⟨15099, 15611, 512, 19, 5, 0, false⟩, ⟨15611, 16123, 512, 18, 4, 0, false⟩,
   ⟨16123, 16635, 512, 17, 4, 0, false⟩, ⟨16635, 17147, 512, 16, 4, 0, false⟩,
   ⟨17147, 17659, 512, 15, 4, 0, false⟩, ⟨17659, 18683, 512, 14, 6, 1, false⟩,
   ⟨18683, 19707, 512, 12, 6, 0, false⟩, ⟨19707, 20731, 512, 10, 5, 0, false⟩,
   ⟨20731, 21755, 512, 8, 5, 0, false⟩, ⟨21755, 22779, 512, 6, 5, 0, false⟩,
   ⟨45558, 47355, 1024, 4, 3, 0, false⟩, ⟨47355, 49152, 1024, 2, 2, 0, false⟩]
def pcp054_od6_s1_boxes : List OddFastBox :=
  pcp054_od6_s1_boxes_c0 ++ pcp054_od6_s1_boxes_c1
private theorem pcp054_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 6 48 1 49152 1024
      7291 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 6 48 1 49152 1024
      3853 512 (pcp054_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_59 <|
  hr
private theorem pcp054_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 6 48 1 49152 1024
      7291 512 pcp054_od6_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od6_s1_99 <|
  checkOddSegFast_nil (by decide)
theorem pcp054_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 6 48 1 49152 1024
      3853 512 pcp054_od6_s1_boxes = true :=
  pcp054_od6_s1_ok_s0 <|
  pcp054_od6_s1_ok_last

theorem pcp054_od6_s1 :
    OnRect 1027 1030 2660 2670 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp054_alpha 48 1 6
        3853 512 49152 1024) :=
  pcp054_oddSeg 6 3853 512 (by decide) 49152 1024 (by decide)
    pcp054_od6_s1_boxes rfl pcp054_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
