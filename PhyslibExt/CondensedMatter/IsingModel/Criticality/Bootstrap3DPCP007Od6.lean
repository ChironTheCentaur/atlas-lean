/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP007Core

/-!
# Parent Odd Continuum Chunk 6 for `[517/1000,5177/10000]x[559/400,2797/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp007_od6_s0_0 :
    pcp007_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_1 :
    pcp007_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_2 :
    pcp007_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_3 :
    pcp007_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_4 :
    pcp007_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_5 :
    pcp007_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_6 :
    pcp007_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_7 :
    pcp007_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_8 :
    pcp007_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_9 :
    pcp007_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_10 :
    pcp007_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_11 :
    pcp007_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_12 :
    pcp007_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_13 :
    pcp007_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_14 :
    pcp007_odBoxOk 6
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_15 :
    pcp007_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_16 :
    pcp007_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_17 :
    pcp007_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_18 :
    pcp007_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_19 :
    pcp007_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_20 :
    pcp007_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_21 :
    pcp007_odBoxOk 6
      ⟨506, 507, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_22 :
    pcp007_odBoxOk 6
      ⟨1014, 1015, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_23 :
    pcp007_odBoxOk 6
      ⟨1015, 1016, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_24 :
    pcp007_odBoxOk 6
      ⟨2032, 2033, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_25 :
    pcp007_odBoxOk 6
      ⟨2033, 2034, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s0_26 :
    pcp007_odBoxOk 6
      ⟨4068, 4069, 512, 47, 20, 2, false⟩ = true := by
  decide +kernel
def pcp007_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 11, 1, true⟩, ⟨113, 114, 16, 41, 9, 1, true⟩,
   ⟨114, 115, 16, 41, 9, 1, true⟩, ⟨115, 116, 16, 41, 9, 1, true⟩, ⟨116, 117, 16, 41, 9, 1, true⟩,
   ⟨117, 118, 16, 41, 9, 1, true⟩, ⟨118, 119, 16, 41, 9, 1, true⟩, ⟨119, 120, 16, 41, 9, 1, true⟩,
   ⟨120, 121, 16, 41, 11, 1, false⟩, ⟨121, 122, 16, 41, 11, 1, false⟩,
   ⟨244, 245, 32, 41, 9, 1, false⟩, ⟨245, 246, 32, 41, 9, 1, false⟩,
   ⟨246, 247, 32, 41, 10, 1, false⟩, ⟨247, 248, 32, 41, 10, 1, false⟩,
   ⟨248, 249, 32, 41, 10, 1, false⟩, ⟨249, 250, 32, 41, 11, 1, false⟩,
   ⟨250, 251, 32, 41, 12, 1, false⟩, ⟨502, 503, 64, 41, 11, 1, false⟩,
   ⟨503, 504, 64, 41, 11, 1, false⟩, ⟨504, 505, 64, 41, 11, 1, false⟩,
   ⟨505, 506, 64, 41, 12, 1, false⟩, ⟨506, 507, 64, 41, 14, 1, false⟩,
   ⟨1014, 1015, 128, 41, 13, 1, false⟩, ⟨1015, 1016, 128, 41, 14, 1, false⟩,
   ⟨2032, 2033, 256, 47, 14, 1, false⟩, ⟨2033, 2034, 256, 47, 15, 1, false⟩,
   ⟨4068, 4069, 512, 47, 20, 2, false⟩]
theorem pcp007_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 6 48 1 4069 512 112 16 pcp007_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od6_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 6
        112 16 4069 512) :=
  pcp007_oddSeg 6 112 16 (by decide) 4069 512 (by decide)
    pcp007_od6_s0_boxes rfl pcp007_od6_s0_ok

theorem pcp007_od6_s1_0 :
    pcp007_odBoxOk 6
      ⟨4077, 4079, 512, 47, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_1 :
    pcp007_odBoxOk 6
      ⟨4079, 4081, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_2 :
    pcp007_odBoxOk 6
      ⟨4081, 4085, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_3 :
    pcp007_odBoxOk 6
      ⟨4085, 4089, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_4 :
    pcp007_odBoxOk 6
      ⟨4089, 4097, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_5 :
    pcp007_odBoxOk 6
      ⟨4097, 4105, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_6 :
    pcp007_odBoxOk 6
      ⟨4105, 4113, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_7 :
    pcp007_odBoxOk 6
      ⟨4113, 4121, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_8 :
    pcp007_odBoxOk 6
      ⟨4121, 4137, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_9 :
    pcp007_odBoxOk 6
      ⟨4137, 4153, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_10 :
    pcp007_odBoxOk 6
      ⟨4153, 4169, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_11 :
    pcp007_odBoxOk 6
      ⟨4169, 4185, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_12 :
    pcp007_odBoxOk 6
      ⟨4185, 4201, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_13 :
    pcp007_odBoxOk 6
      ⟨4201, 4233, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_14 :
    pcp007_odBoxOk 6
      ⟨4233, 4265, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_15 :
    pcp007_odBoxOk 6
      ⟨4265, 4297, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_16 :
    pcp007_odBoxOk 6
      ⟨4297, 4329, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_17 :
    pcp007_odBoxOk 6
      ⟨4329, 4361, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_18 :
    pcp007_odBoxOk 6
      ⟨4361, 4393, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_19 :
    pcp007_odBoxOk 6
      ⟨4393, 4425, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_20 :
    pcp007_odBoxOk 6
      ⟨4425, 4457, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_21 :
    pcp007_odBoxOk 6
      ⟨4457, 4489, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_22 :
    pcp007_odBoxOk 6
      ⟨4489, 4521, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_23 :
    pcp007_odBoxOk 6
      ⟨4521, 4585, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_24 :
    pcp007_odBoxOk 6
      ⟨4585, 4649, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_25 :
    pcp007_odBoxOk 6
      ⟨4649, 4713, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_26 :
    pcp007_odBoxOk 6
      ⟨4713, 4777, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_27 :
    pcp007_odBoxOk 6
      ⟨4777, 4841, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_28 :
    pcp007_odBoxOk 6
      ⟨4841, 4905, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_29 :
    pcp007_odBoxOk 6
      ⟨4905, 4969, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_30 :
    pcp007_odBoxOk 6
      ⟨4969, 5033, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_31 :
    pcp007_odBoxOk 6
      ⟨5033, 5097, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_32 :
    pcp007_odBoxOk 6
      ⟨5097, 5161, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_33 :
    pcp007_odBoxOk 6
      ⟨5161, 5225, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_34 :
    pcp007_odBoxOk 6
      ⟨5225, 5289, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_35 :
    pcp007_odBoxOk 6
      ⟨5289, 5353, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_36 :
    pcp007_odBoxOk 6
      ⟨5353, 5417, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_37 :
    pcp007_odBoxOk 6
      ⟨5417, 5481, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_38 :
    pcp007_odBoxOk 6
      ⟨5481, 5545, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_39 :
    pcp007_odBoxOk 6
      ⟨5545, 5609, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_40 :
    pcp007_odBoxOk 6
      ⟨5609, 5641, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_41 :
    pcp007_odBoxOk 6
      ⟨5641, 5673, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_42 :
    pcp007_odBoxOk 6
      ⟨5673, 5705, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_43 :
    pcp007_odBoxOk 6
      ⟨5705, 5737, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_44 :
    pcp007_odBoxOk 6
      ⟨5737, 5769, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_45 :
    pcp007_odBoxOk 6
      ⟨5769, 5801, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_46 :
    pcp007_odBoxOk 6
      ⟨5801, 5833, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_47 :
    pcp007_odBoxOk 6
      ⟨5833, 5865, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_48 :
    pcp007_odBoxOk 6
      ⟨5865, 5897, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_49 :
    pcp007_odBoxOk 6
      ⟨5897, 5929, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_50 :
    pcp007_odBoxOk 6
      ⟨5929, 5961, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_51 :
    pcp007_odBoxOk 6
      ⟨5961, 5993, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_52 :
    pcp007_odBoxOk 6
      ⟨5993, 6025, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_53 :
    pcp007_odBoxOk 6
      ⟨6025, 6041, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_54 :
    pcp007_odBoxOk 6
      ⟨6041, 6057, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_55 :
    pcp007_odBoxOk 6
      ⟨6057, 6073, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_56 :
    pcp007_odBoxOk 6
      ⟨6073, 6089, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_57 :
    pcp007_odBoxOk 6
      ⟨6089, 6105, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_58 :
    pcp007_odBoxOk 6
      ⟨6105, 6121, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_59 :
    pcp007_odBoxOk 6
      ⟨6121, 6137, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_60 :
    pcp007_odBoxOk 6
      ⟨6137, 6153, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_61 :
    pcp007_odBoxOk 6
      ⟨6153, 6161, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_62 :
    pcp007_odBoxOk 6
      ⟨6161, 6169, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_63 :
    pcp007_odBoxOk 6
      ⟨6169, 6177, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_64 :
    pcp007_odBoxOk 6
      ⟨6177, 6185, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_65 :
    pcp007_odBoxOk 6
      ⟨6185, 6193, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_66 :
    pcp007_odBoxOk 6
      ⟨6193, 6201, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_67 :
    pcp007_odBoxOk 6
      ⟨6201, 6209, 512, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_68 :
    pcp007_odBoxOk 6
      ⟨6209, 6217, 512, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_69 :
    pcp007_odBoxOk 6
      ⟨6217, 6225, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_70 :
    pcp007_odBoxOk 6
      ⟨6225, 6233, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_71 :
    pcp007_odBoxOk 6
      ⟨6233, 6241, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_72 :
    pcp007_odBoxOk 6
      ⟨6241, 6249, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_73 :
    pcp007_odBoxOk 6
      ⟨6249, 6257, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_74 :
    pcp007_odBoxOk 6
      ⟨6257, 6273, 512, 36, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_75 :
    pcp007_odBoxOk 6
      ⟨6273, 6289, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_76 :
    pcp007_odBoxOk 6
      ⟨6289, 6305, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_77 :
    pcp007_odBoxOk 6
      ⟨6305, 6321, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_78 :
    pcp007_odBoxOk 6
      ⟨6321, 6337, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_79 :
    pcp007_odBoxOk 6
      ⟨6337, 6353, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_80 :
    pcp007_odBoxOk 6
      ⟨6353, 6369, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_81 :
    pcp007_odBoxOk 6
      ⟨6369, 6401, 512, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_82 :
    pcp007_odBoxOk 6
      ⟨6401, 6433, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_83 :
    pcp007_odBoxOk 6
      ⟨6433, 6465, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_84 :
    pcp007_odBoxOk 6
      ⟨6465, 6497, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_85 :
    pcp007_odBoxOk 6
      ⟨6497, 6529, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_86 :
    pcp007_odBoxOk 6
      ⟨6529, 6561, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_87 :
    pcp007_odBoxOk 6
      ⟨6561, 6593, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_88 :
    pcp007_odBoxOk 6
      ⟨6593, 6625, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_89 :
    pcp007_odBoxOk 6
      ⟨6625, 6657, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_90 :
    pcp007_odBoxOk 6
      ⟨6657, 6721, 512, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_91 :
    pcp007_odBoxOk 6
      ⟨6721, 6785, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_92 :
    pcp007_odBoxOk 6
      ⟨6785, 6849, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_93 :
    pcp007_odBoxOk 6
      ⟨6849, 6913, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_94 :
    pcp007_odBoxOk 6
      ⟨6913, 6977, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_95 :
    pcp007_odBoxOk 6
      ⟨6977, 7041, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_96 :
    pcp007_odBoxOk 6
      ⟨7041, 7105, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_97 :
    pcp007_odBoxOk 6
      ⟨7105, 7169, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_98 :
    pcp007_odBoxOk 6
      ⟨7169, 7233, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_99 :
    pcp007_odBoxOk 6
      ⟨7233, 7297, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_100 :
    pcp007_odBoxOk 6
      ⟨7297, 7361, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_101 :
    pcp007_odBoxOk 6
      ⟨7361, 7489, 512, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_102 :
    pcp007_odBoxOk 6
      ⟨7489, 7617, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_103 :
    pcp007_odBoxOk 6
      ⟨7617, 7745, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_104 :
    pcp007_odBoxOk 6
      ⟨7745, 7873, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_105 :
    pcp007_odBoxOk 6
      ⟨7873, 8001, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_106 :
    pcp007_odBoxOk 6
      ⟨8001, 8129, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_107 :
    pcp007_odBoxOk 6
      ⟨8129, 8257, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_108 :
    pcp007_odBoxOk 6
      ⟨8257, 8385, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_109 :
    pcp007_odBoxOk 6
      ⟨8385, 8513, 512, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_110 :
    pcp007_odBoxOk 6
      ⟨8513, 8641, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_111 :
    pcp007_odBoxOk 6
      ⟨8641, 8769, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_112 :
    pcp007_odBoxOk 6
      ⟨8769, 8897, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_113 :
    pcp007_odBoxOk 6
      ⟨8897, 9025, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_114 :
    pcp007_odBoxOk 6
      ⟨9025, 9281, 512, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_115 :
    pcp007_odBoxOk 6
      ⟨9281, 9537, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_116 :
    pcp007_odBoxOk 6
      ⟨9537, 9793, 512, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_117 :
    pcp007_odBoxOk 6
      ⟨9793, 10049, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_118 :
    pcp007_odBoxOk 6
      ⟨10049, 10305, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_119 :
    pcp007_odBoxOk 6
      ⟨10305, 10561, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_120 :
    pcp007_odBoxOk 6
      ⟨10561, 10817, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_121 :
    pcp007_odBoxOk 6
      ⟨10817, 11073, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_122 :
    pcp007_odBoxOk 6
      ⟨11073, 11329, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_123 :
    pcp007_odBoxOk 6
      ⟨11329, 11585, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_124 :
    pcp007_odBoxOk 6
      ⟨11585, 11841, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_125 :
    pcp007_odBoxOk 6
      ⟨11841, 12097, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_126 :
    pcp007_odBoxOk 6
      ⟨12097, 12353, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_127 :
    pcp007_odBoxOk 6
      ⟨12353, 12609, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_128 :
    pcp007_odBoxOk 6
      ⟨12609, 12865, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_129 :
    pcp007_odBoxOk 6
      ⟨12865, 13377, 512, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_130 :
    pcp007_odBoxOk 6
      ⟨13377, 13889, 512, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_131 :
    pcp007_odBoxOk 6
      ⟨13889, 14401, 512, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_132 :
    pcp007_odBoxOk 6
      ⟨14401, 14913, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_133 :
    pcp007_odBoxOk 6
      ⟨14913, 15425, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_134 :
    pcp007_odBoxOk 6
      ⟨15425, 15937, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_135 :
    pcp007_odBoxOk 6
      ⟨15937, 16449, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_136 :
    pcp007_odBoxOk 6
      ⟨16449, 16961, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_137 :
    pcp007_odBoxOk 6
      ⟨16961, 17473, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_138 :
    pcp007_odBoxOk 6
      ⟨17473, 17985, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_139 :
    pcp007_odBoxOk 6
      ⟨17985, 18497, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_140 :
    pcp007_odBoxOk 6
      ⟨18497, 19009, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_141 :
    pcp007_odBoxOk 6
      ⟨19009, 19521, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_142 :
    pcp007_odBoxOk 6
      ⟨19521, 20033, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_143 :
    pcp007_odBoxOk 6
      ⟨20033, 20545, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_144 :
    pcp007_odBoxOk 6
      ⟨20545, 21057, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_145 :
    pcp007_odBoxOk 6
      ⟨21057, 21569, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_146 :
    pcp007_odBoxOk 6
      ⟨21569, 22593, 512, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_147 :
    pcp007_odBoxOk 6
      ⟨45186, 47169, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od6_s1_148 :
    pcp007_odBoxOk 6
      ⟨47169, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp007_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨4077, 4079, 512, 47, 17, 1, false⟩, ⟨4079, 4081, 512, 47, 14, 1, false⟩,
   ⟨4081, 4085, 512, 41, 14, 1, false⟩, ⟨4085, 4089, 512, 41, 13, 1, false⟩,
   ⟨4089, 4097, 512, 41, 15, 1, false⟩, ⟨4097, 4105, 512, 40, 12, 1, false⟩,
   ⟨4105, 4113, 512, 40, 11, 1, false⟩, ⟨4113, 4121, 512, 40, 11, 1, false⟩,
   ⟨4121, 4137, 512, 40, 13, 1, false⟩, ⟨4137, 4153, 512, 40, 11, 1, false⟩,
   ⟨4153, 4169, 512, 40, 10, 1, false⟩, ⟨4169, 4185, 512, 40, 10, 1, false⟩,
   ⟨4185, 4201, 512, 40, 9, 1, false⟩, ⟨4201, 4233, 512, 40, 12, 1, false⟩,
   ⟨4233, 4265, 512, 40, 10, 1, false⟩, ⟨4265, 4297, 512, 40, 9, 1, false⟩,
   ⟨4297, 4329, 512, 40, 9, 1, false⟩, ⟨4329, 4361, 512, 40, 9, 1, false⟩,
   ⟨4361, 4393, 512, 40, 8, 1, false⟩, ⟨4393, 4425, 512, 40, 8, 1, false⟩,
   ⟨4425, 4457, 512, 40, 8, 1, false⟩, ⟨4457, 4489, 512, 40, 8, 1, false⟩,
   ⟨4489, 4521, 512, 40, 8, 1, false⟩, ⟨4521, 4585, 512, 40, 11, 1, false⟩,
   ⟨4585, 4649, 512, 40, 9, 1, false⟩, ⟨4649, 4713, 512, 39, 9, 1, false⟩,
   ⟨4713, 4777, 512, 39, 8, 1, false⟩, ⟨4777, 4841, 512, 39, 8, 1, false⟩,
   ⟨4841, 4905, 512, 39, 8, 1, false⟩, ⟨4905, 4969, 512, 39, 8, 1, false⟩,
   ⟨4969, 5033, 512, 39, 8, 1, false⟩, ⟨5033, 5097, 512, 39, 8, 1, false⟩,
   ⟨5097, 5161, 512, 39, 8, 1, false⟩, ⟨5161, 5225, 512, 38, 8, 1, false⟩,
   ⟨5225, 5289, 512, 38, 8, 1, false⟩, ⟨5289, 5353, 512, 38, 8, 1, false⟩,
   ⟨5353, 5417, 512, 38, 8, 1, false⟩, ⟨5417, 5481, 512, 38, 8, 1, false⟩,
   ⟨5481, 5545, 512, 38, 9, 1, false⟩, ⟨5545, 5609, 512, 38, 9, 1, false⟩,
   ⟨5609, 5641, 512, 38, 7, 1, false⟩, ⟨5641, 5673, 512, 37, 7, 1, false⟩,
   ⟨5673, 5705, 512, 37, 7, 1, false⟩, ⟨5705, 5737, 512, 37, 7, 1, false⟩,
   ⟨5737, 5769, 512, 37, 7, 1, false⟩, ⟨5769, 5801, 512, 37, 7, 1, false⟩,
   ⟨5801, 5833, 512, 37, 8, 1, false⟩, ⟨5833, 5865, 512, 37, 8, 1, false⟩,
   ⟨5865, 5897, 512, 37, 8, 1, false⟩, ⟨5897, 5929, 512, 37, 8, 1, false⟩,
   ⟨5929, 5961, 512, 37, 9, 1, false⟩, ⟨5961, 5993, 512, 37, 9, 1, false⟩,
   ⟨5993, 6025, 512, 37, 10, 1, false⟩, ⟨6025, 6041, 512, 37, 8, 1, false⟩,
   ⟨6041, 6057, 512, 37, 9, 1, false⟩, ⟨6057, 6073, 512, 37, 9, 1, false⟩,
   ⟨6073, 6089, 512, 37, 9, 1, false⟩, ⟨6089, 6105, 512, 37, 9, 1, false⟩,
   ⟨6105, 6121, 512, 37, 9, 1, false⟩, ⟨6121, 6137, 512, 37, 10, 1, false⟩]
def pcp007_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨6137, 6153, 512, 37, 11, 1, false⟩, ⟨6153, 6161, 512, 36, 9, 1, false⟩,
   ⟨6161, 6169, 512, 36, 9, 1, false⟩, ⟨6169, 6177, 512, 36, 10, 1, false⟩,
   ⟨6177, 6185, 512, 36, 10, 1, false⟩, ⟨6185, 6193, 512, 36, 10, 1, false⟩,
   ⟨6193, 6201, 512, 36, 10, 1, false⟩, ⟨6201, 6209, 512, 36, 11, 1, false⟩,
   ⟨6209, 6217, 512, 36, 11, 1, false⟩, ⟨6217, 6225, 512, 36, 10, 1, false⟩,
   ⟨6225, 6233, 512, 36, 10, 1, false⟩, ⟨6233, 6241, 512, 36, 10, 1, false⟩,
   ⟨6241, 6249, 512, 36, 10, 1, false⟩, ⟨6249, 6257, 512, 36, 9, 1, false⟩,
   ⟨6257, 6273, 512, 36, 13, 1, false⟩, ⟨6273, 6289, 512, 36, 10, 1, false⟩,
   ⟨6289, 6305, 512, 36, 9, 1, false⟩, ⟨6305, 6321, 512, 36, 9, 1, false⟩,
   ⟨6321, 6337, 512, 36, 9, 1, false⟩, ⟨6337, 6353, 512, 36, 9, 1, false⟩,
   ⟨6353, 6369, 512, 36, 8, 1, false⟩, ⟨6369, 6401, 512, 36, 11, 1, false⟩,
   ⟨6401, 6433, 512, 36, 9, 1, false⟩, ⟨6433, 6465, 512, 36, 9, 1, false⟩,
   ⟨6465, 6497, 512, 36, 8, 1, false⟩, ⟨6497, 6529, 512, 36, 8, 1, false⟩,
   ⟨6529, 6561, 512, 36, 7, 1, false⟩, ⟨6561, 6593, 512, 36, 7, 1, false⟩,
   ⟨6593, 6625, 512, 36, 7, 1, false⟩, ⟨6625, 6657, 512, 36, 7, 1, false⟩,
   ⟨6657, 6721, 512, 35, 9, 1, false⟩, ⟨6721, 6785, 512, 35, 8, 1, false⟩,
   ⟨6785, 6849, 512, 35, 7, 1, false⟩, ⟨6849, 6913, 512, 35, 7, 1, false⟩,
   ⟨6913, 6977, 512, 35, 7, 1, false⟩, ⟨6977, 7041, 512, 35, 7, 1, false⟩,
   ⟨7041, 7105, 512, 35, 6, 1, false⟩, ⟨7105, 7169, 512, 35, 6, 1, false⟩,
   ⟨7169, 7233, 512, 34, 6, 1, false⟩, ⟨7233, 7297, 512, 34, 6, 1, false⟩,
   ⟨7297, 7361, 512, 34, 5, 1, false⟩, ⟨7361, 7489, 512, 34, 8, 1, false⟩,
   ⟨7489, 7617, 512, 34, 7, 1, false⟩, ⟨7617, 7745, 512, 34, 7, 1, false⟩,
   ⟨7745, 7873, 512, 33, 6, 1, false⟩, ⟨7873, 8001, 512, 33, 6, 1, false⟩,
   ⟨8001, 8129, 512, 33, 6, 1, false⟩, ⟨8129, 8257, 512, 33, 5, 1, false⟩,
   ⟨8257, 8385, 512, 32, 5, 1, false⟩, ⟨8385, 8513, 512, 32, 7, 0, false⟩,
   ⟨8513, 8641, 512, 32, 6, 0, false⟩, ⟨8641, 8769, 512, 32, 5, 0, false⟩,
   ⟨8769, 8897, 512, 31, 5, 0, false⟩, ⟨8897, 9025, 512, 31, 5, 0, false⟩,
   ⟨9025, 9281, 512, 31, 7, 1, false⟩, ⟨9281, 9537, 512, 30, 6, 1, false⟩,
   ⟨9537, 9793, 512, 30, 7, 0, false⟩, ⟨9793, 10049, 512, 29, 6, 0, false⟩,
   ⟨10049, 10305, 512, 29, 5, 0, false⟩, ⟨10305, 10561, 512, 28, 5, 0, false⟩]
def pcp007_od6_s1_boxes_c2 : List OddFastBox :=
  [⟨10561, 10817, 512, 28, 5, 0, false⟩, ⟨10817, 11073, 512, 27, 5, 0, false⟩,
   ⟨11073, 11329, 512, 27, 5, 0, false⟩, ⟨11329, 11585, 512, 26, 5, 0, false⟩,
   ⟨11585, 11841, 512, 26, 5, 0, false⟩, ⟨11841, 12097, 512, 25, 5, 0, false⟩,
   ⟨12097, 12353, 512, 25, 5, 0, false⟩, ⟨12353, 12609, 512, 24, 5, 0, false⟩,
   ⟨12609, 12865, 512, 24, 4, 0, false⟩, ⟨12865, 13377, 512, 23, 7, 1, false⟩,
   ⟨13377, 13889, 512, 22, 6, 0, false⟩, ⟨13889, 14401, 512, 21, 6, 0, false⟩,
   ⟨14401, 14913, 512, 20, 5, 0, false⟩, ⟨14913, 15425, 512, 19, 5, 0, false⟩,
   ⟨15425, 15937, 512, 18, 5, 0, false⟩, ⟨15937, 16449, 512, 17, 5, 0, false⟩,
   ⟨16449, 16961, 512, 16, 5, 0, false⟩, ⟨16961, 17473, 512, 15, 5, 0, false⟩,
   ⟨17473, 17985, 512, 14, 5, 0, false⟩, ⟨17985, 18497, 512, 13, 5, 0, false⟩,
   ⟨18497, 19009, 512, 12, 5, 0, false⟩, ⟨19009, 19521, 512, 11, 4, 0, false⟩,
   ⟨19521, 20033, 512, 10, 4, 0, false⟩, ⟨20033, 20545, 512, 9, 4, 0, false⟩,
   ⟨20545, 21057, 512, 8, 4, 0, false⟩, ⟨21057, 21569, 512, 7, 4, 0, false⟩,
   ⟨21569, 22593, 512, 6, 6, 1, false⟩, ⟨45186, 47169, 1024, 4, 4, 0, false⟩,
   ⟨47169, 49152, 1024, 2, 2, 0, false⟩]
def pcp007_od6_s1_boxes : List OddFastBox :=
  pcp007_od6_s1_boxes_c0 ++ pcp007_od6_s1_boxes_c1 ++ pcp007_od6_s1_boxes_c2
private theorem pcp007_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 6 48 1 49152 1024
      6137 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 6 48 1 49152 1024
      4077 512 (pcp007_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_59 <|
  hr
private theorem pcp007_od6_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 6 48 1 49152 1024
      10561 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 6 48 1 49152 1024
      6137 512 (pcp007_od6_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_119 <|
  hr
private theorem pcp007_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 6 48 1 49152 1024
      10561 512 pcp007_od6_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od6_s1_148 <|
  checkOddSegFast_nil (by decide)
theorem pcp007_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 6 48 1 49152 1024
      4077 512 pcp007_od6_s1_boxes = true :=
  pcp007_od6_s1_ok_s0 <|
  pcp007_od6_s1_ok_s1 <|
  pcp007_od6_s1_ok_last

theorem pcp007_od6_s1 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 6
        4077 512 49152 1024) :=
  pcp007_oddSeg 6 4077 512 (by decide) 49152 1024 (by decide)
    pcp007_od6_s1_boxes rfl pcp007_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
