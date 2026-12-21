/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP062Core

/-!
# Parent Odd Continuum Chunk 3 for `[517/1000,324/625]x[697/500,349/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp062_od3_s0_0 :
    pcp062_odBoxOk 3
      ⟨256, 257, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_1 :
    pcp062_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_2 :
    pcp062_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_3 :
    pcp062_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_4 :
    pcp062_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_5 :
    pcp062_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_6 :
    pcp062_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_7 :
    pcp062_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_8 :
    pcp062_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_9 :
    pcp062_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_10 :
    pcp062_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_11 :
    pcp062_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_12 :
    pcp062_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_13 :
    pcp062_odBoxOk 3
      ⟨281, 283, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_14 :
    pcp062_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_15 :
    pcp062_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_16 :
    pcp062_odBoxOk 3
      ⟨285, 286, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_17 :
    pcp062_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_18 :
    pcp062_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_19 :
    pcp062_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_20 :
    pcp062_odBoxOk 3
      ⟨577, 578, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_21 :
    pcp062_odBoxOk 3
      ⟨578, 579, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_22 :
    pcp062_odBoxOk 3
      ⟨1158, 1159, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_23 :
    pcp062_odBoxOk 3
      ⟨1159, 1160, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_24 :
    pcp062_odBoxOk 3
      ⟨1160, 1161, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_25 :
    pcp062_odBoxOk 3
      ⟨1161, 1162, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_26 :
    pcp062_odBoxOk 3
      ⟨2324, 2325, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s0_27 :
    pcp062_odBoxOk 3
      ⟨4650, 4651, 1024, 50, 23, 1, false⟩ = true := by
  decide +kernel
def pcp062_od3_s0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 14, 1, true⟩, ⟨257, 259, 64, 44, 14, 1, true⟩,
   ⟨259, 261, 64, 44, 13, 1, true⟩, ⟨261, 263, 64, 44, 12, 1, true⟩,
   ⟨263, 265, 64, 44, 12, 1, true⟩, ⟨265, 267, 64, 44, 12, 1, true⟩,
   ⟨267, 269, 64, 44, 12, 1, true⟩, ⟨269, 271, 64, 44, 12, 1, true⟩,
   ⟨271, 273, 64, 44, 12, 1, true⟩, ⟨273, 275, 64, 44, 13, 1, true⟩,
   ⟨275, 277, 64, 44, 13, 1, true⟩, ⟨277, 279, 64, 44, 14, 1, true⟩,
   ⟨279, 281, 64, 44, 14, 1, true⟩, ⟨281, 283, 64, 44, 16, 1, true⟩,
   ⟨283, 284, 64, 44, 13, 1, true⟩, ⟨284, 285, 64, 44, 13, 1, true⟩,
   ⟨285, 286, 64, 44, 14, 1, true⟩, ⟨286, 287, 64, 44, 14, 1, true⟩,
   ⟨287, 288, 64, 44, 14, 1, true⟩, ⟨576, 577, 128, 44, 14, 1, false⟩,
   ⟨577, 578, 128, 44, 15, 1, false⟩, ⟨578, 579, 128, 44, 16, 1, false⟩,
   ⟨1158, 1159, 256, 50, 15, 1, false⟩, ⟨1159, 1160, 256, 50, 15, 1, false⟩,
   ⟨1160, 1161, 256, 50, 16, 1, false⟩, ⟨1161, 1162, 256, 50, 17, 1, false⟩,
   ⟨2324, 2325, 512, 50, 17, 1, false⟩, ⟨4650, 4651, 1024, 50, 23, 1, false⟩]
theorem pcp062_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 3 48 1 4651 1024 256 64 pcp062_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp062_od3_s0 :
    OnRect 2585 2592 6970 6980 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp062_alpha 48 1 3
        256 64 4651 1024) :=
  pcp062_oddSeg 3 256 64 (by decide) 4651 1024 (by decide)
    pcp062_od3_s0_boxes rfl pcp062_od3_s0_ok

theorem pcp062_od3_s1_0 :
    pcp062_odBoxOk 3
      ⟨4843, 4845, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_1 :
    pcp062_odBoxOk 3
      ⟨4845, 4849, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_2 :
    pcp062_odBoxOk 3
      ⟨4849, 4857, 1024, 44, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_3 :
    pcp062_odBoxOk 3
      ⟨4857, 4865, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_4 :
    pcp062_odBoxOk 3
      ⟨4865, 4873, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_5 :
    pcp062_odBoxOk 3
      ⟨4873, 4881, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_6 :
    pcp062_odBoxOk 3
      ⟨4881, 4889, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_7 :
    pcp062_odBoxOk 3
      ⟨4889, 4897, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_8 :
    pcp062_odBoxOk 3
      ⟨4897, 4905, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_9 :
    pcp062_odBoxOk 3
      ⟨4905, 4921, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_10 :
    pcp062_odBoxOk 3
      ⟨4921, 4937, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_11 :
    pcp062_odBoxOk 3
      ⟨4937, 4953, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_12 :
    pcp062_odBoxOk 3
      ⟨4953, 4969, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_13 :
    pcp062_odBoxOk 3
      ⟨4969, 4985, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_14 :
    pcp062_odBoxOk 3
      ⟨4985, 5001, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_15 :
    pcp062_odBoxOk 3
      ⟨5001, 5017, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_16 :
    pcp062_odBoxOk 3
      ⟨5017, 5033, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_17 :
    pcp062_odBoxOk 3
      ⟨5033, 5049, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_18 :
    pcp062_odBoxOk 3
      ⟨5049, 5065, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_19 :
    pcp062_odBoxOk 3
      ⟨5065, 5081, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_20 :
    pcp062_odBoxOk 3
      ⟨5081, 5097, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_21 :
    pcp062_odBoxOk 3
      ⟨5097, 5113, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_22 :
    pcp062_odBoxOk 3
      ⟨5113, 5129, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_23 :
    pcp062_odBoxOk 3
      ⟨5129, 5161, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_24 :
    pcp062_odBoxOk 3
      ⟨5161, 5193, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_25 :
    pcp062_odBoxOk 3
      ⟨5193, 5225, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_26 :
    pcp062_odBoxOk 3
      ⟨5225, 5257, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_27 :
    pcp062_odBoxOk 3
      ⟨5257, 5289, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_28 :
    pcp062_odBoxOk 3
      ⟨5289, 5321, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_29 :
    pcp062_odBoxOk 3
      ⟨5321, 5353, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_30 :
    pcp062_odBoxOk 3
      ⟨5353, 5385, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_31 :
    pcp062_odBoxOk 3
      ⟨5385, 5417, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_32 :
    pcp062_odBoxOk 3
      ⟨5417, 5449, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_33 :
    pcp062_odBoxOk 3
      ⟨5449, 5481, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_34 :
    pcp062_odBoxOk 3
      ⟨5481, 5513, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_35 :
    pcp062_odBoxOk 3
      ⟨5513, 5545, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_36 :
    pcp062_odBoxOk 3
      ⟨5545, 5577, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_37 :
    pcp062_odBoxOk 3
      ⟨5577, 5609, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_38 :
    pcp062_odBoxOk 3
      ⟨5609, 5641, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_39 :
    pcp062_odBoxOk 3
      ⟨5641, 5673, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_40 :
    pcp062_odBoxOk 3
      ⟨5673, 5705, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_41 :
    pcp062_odBoxOk 3
      ⟨5705, 5737, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_42 :
    pcp062_odBoxOk 3
      ⟨5737, 5769, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_43 :
    pcp062_odBoxOk 3
      ⟨5769, 5801, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_44 :
    pcp062_odBoxOk 3
      ⟨5801, 5833, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_45 :
    pcp062_odBoxOk 3
      ⟨5833, 5849, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_46 :
    pcp062_odBoxOk 3
      ⟨5849, 5865, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_47 :
    pcp062_odBoxOk 3
      ⟨5865, 5881, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_48 :
    pcp062_odBoxOk 3
      ⟨5881, 5897, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_49 :
    pcp062_odBoxOk 3
      ⟨5897, 5913, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_50 :
    pcp062_odBoxOk 3
      ⟨5913, 5929, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_51 :
    pcp062_odBoxOk 3
      ⟨5929, 5945, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_52 :
    pcp062_odBoxOk 3
      ⟨5945, 5961, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_53 :
    pcp062_odBoxOk 3
      ⟨5961, 5977, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_54 :
    pcp062_odBoxOk 3
      ⟨5977, 5993, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_55 :
    pcp062_odBoxOk 3
      ⟨5993, 6009, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_56 :
    pcp062_odBoxOk 3
      ⟨6009, 6025, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_57 :
    pcp062_odBoxOk 3
      ⟨6025, 6041, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_58 :
    pcp062_odBoxOk 3
      ⟨6041, 6057, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_59 :
    pcp062_odBoxOk 3
      ⟨6057, 6073, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_60 :
    pcp062_odBoxOk 3
      ⟨6073, 6089, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_61 :
    pcp062_odBoxOk 3
      ⟨6089, 6105, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_62 :
    pcp062_odBoxOk 3
      ⟨6105, 6121, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_63 :
    pcp062_odBoxOk 3
      ⟨6121, 6137, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_64 :
    pcp062_odBoxOk 3
      ⟨6137, 6153, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_65 :
    pcp062_odBoxOk 3
      ⟨6153, 6169, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_66 :
    pcp062_odBoxOk 3
      ⟨6169, 6185, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_67 :
    pcp062_odBoxOk 3
      ⟨6185, 6201, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_68 :
    pcp062_odBoxOk 3
      ⟨6201, 6217, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_69 :
    pcp062_odBoxOk 3
      ⟨6217, 6233, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_70 :
    pcp062_odBoxOk 3
      ⟨6233, 6249, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_71 :
    pcp062_odBoxOk 3
      ⟨6249, 6265, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_72 :
    pcp062_odBoxOk 3
      ⟨6265, 6281, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_73 :
    pcp062_odBoxOk 3
      ⟨6281, 6297, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_74 :
    pcp062_odBoxOk 3
      ⟨6297, 6313, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_75 :
    pcp062_odBoxOk 3
      ⟨6313, 6329, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_76 :
    pcp062_odBoxOk 3
      ⟨6329, 6345, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_77 :
    pcp062_odBoxOk 3
      ⟨6345, 6361, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_78 :
    pcp062_odBoxOk 3
      ⟨6361, 6377, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_79 :
    pcp062_odBoxOk 3
      ⟨6377, 6393, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_80 :
    pcp062_odBoxOk 3
      ⟨6393, 6425, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_81 :
    pcp062_odBoxOk 3
      ⟨6425, 6457, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_82 :
    pcp062_odBoxOk 3
      ⟨6457, 6489, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_83 :
    pcp062_odBoxOk 3
      ⟨6489, 6521, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_84 :
    pcp062_odBoxOk 3
      ⟨6521, 6553, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_85 :
    pcp062_odBoxOk 3
      ⟨6553, 6585, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_86 :
    pcp062_odBoxOk 3
      ⟨6585, 6617, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_87 :
    pcp062_odBoxOk 3
      ⟨6617, 6649, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_88 :
    pcp062_odBoxOk 3
      ⟨6649, 6681, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_89 :
    pcp062_odBoxOk 3
      ⟨6681, 6713, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_90 :
    pcp062_odBoxOk 3
      ⟨6713, 6745, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_91 :
    pcp062_odBoxOk 3
      ⟨6745, 6777, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_92 :
    pcp062_odBoxOk 3
      ⟨6777, 6841, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_93 :
    pcp062_odBoxOk 3
      ⟨6841, 6905, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_94 :
    pcp062_odBoxOk 3
      ⟨6905, 6969, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_95 :
    pcp062_odBoxOk 3
      ⟨6969, 7033, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_96 :
    pcp062_odBoxOk 3
      ⟨7033, 7097, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_97 :
    pcp062_odBoxOk 3
      ⟨7097, 7161, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_98 :
    pcp062_odBoxOk 3
      ⟨7161, 7225, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_99 :
    pcp062_odBoxOk 3
      ⟨7225, 7289, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_100 :
    pcp062_odBoxOk 3
      ⟨7289, 7353, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_101 :
    pcp062_odBoxOk 3
      ⟨7353, 7417, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_102 :
    pcp062_odBoxOk 3
      ⟨7417, 7481, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_103 :
    pcp062_odBoxOk 3
      ⟨7481, 7545, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_104 :
    pcp062_odBoxOk 3
      ⟨7545, 7609, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_105 :
    pcp062_odBoxOk 3
      ⟨7609, 7673, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_106 :
    pcp062_odBoxOk 3
      ⟨7673, 7801, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_107 :
    pcp062_odBoxOk 3
      ⟨7801, 7929, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_108 :
    pcp062_odBoxOk 3
      ⟨7929, 8057, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_109 :
    pcp062_odBoxOk 3
      ⟨8057, 8185, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_110 :
    pcp062_odBoxOk 3
      ⟨8185, 8313, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_111 :
    pcp062_odBoxOk 3
      ⟨8313, 8441, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_112 :
    pcp062_odBoxOk 3
      ⟨8441, 8569, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_113 :
    pcp062_odBoxOk 3
      ⟨8569, 8697, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_114 :
    pcp062_odBoxOk 3
      ⟨8697, 8825, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_115 :
    pcp062_odBoxOk 3
      ⟨8825, 8953, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_116 :
    pcp062_odBoxOk 3
      ⟨8953, 9081, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_117 :
    pcp062_odBoxOk 3
      ⟨9081, 9209, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_118 :
    pcp062_odBoxOk 3
      ⟨9209, 9337, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_119 :
    pcp062_odBoxOk 3
      ⟨9337, 9465, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_120 :
    pcp062_odBoxOk 3
      ⟨9465, 9593, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_121 :
    pcp062_odBoxOk 3
      ⟨9593, 9721, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_122 :
    pcp062_odBoxOk 3
      ⟨9721, 9977, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_123 :
    pcp062_odBoxOk 3
      ⟨9977, 10233, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_124 :
    pcp062_odBoxOk 3
      ⟨10233, 10489, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_125 :
    pcp062_odBoxOk 3
      ⟨10489, 10745, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_126 :
    pcp062_odBoxOk 3
      ⟨10745, 11001, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_127 :
    pcp062_odBoxOk 3
      ⟨11001, 11257, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_128 :
    pcp062_odBoxOk 3
      ⟨11257, 11513, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_129 :
    pcp062_odBoxOk 3
      ⟨11513, 11769, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_130 :
    pcp062_odBoxOk 3
      ⟨11769, 12025, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_131 :
    pcp062_odBoxOk 3
      ⟨12025, 12281, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_132 :
    pcp062_odBoxOk 3
      ⟨12281, 12537, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_133 :
    pcp062_odBoxOk 3
      ⟨12537, 12793, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_134 :
    pcp062_odBoxOk 3
      ⟨12793, 13049, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_135 :
    pcp062_odBoxOk 3
      ⟨13049, 13305, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_136 :
    pcp062_odBoxOk 3
      ⟨13305, 13561, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_137 :
    pcp062_odBoxOk 3
      ⟨13561, 13817, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_138 :
    pcp062_odBoxOk 3
      ⟨13817, 14329, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_139 :
    pcp062_odBoxOk 3
      ⟨14329, 14841, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_140 :
    pcp062_odBoxOk 3
      ⟨14841, 15353, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_141 :
    pcp062_odBoxOk 3
      ⟨15353, 15865, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_142 :
    pcp062_odBoxOk 3
      ⟨15865, 16377, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_143 :
    pcp062_odBoxOk 3
      ⟨16377, 16889, 1024, 33, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_144 :
    pcp062_odBoxOk 3
      ⟨16889, 17401, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_145 :
    pcp062_odBoxOk 3
      ⟨17401, 17913, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_146 :
    pcp062_odBoxOk 3
      ⟨17913, 18425, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_147 :
    pcp062_odBoxOk 3
      ⟨18425, 18937, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_148 :
    pcp062_odBoxOk 3
      ⟨18937, 19449, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_149 :
    pcp062_odBoxOk 3
      ⟨19449, 19961, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_150 :
    pcp062_odBoxOk 3
      ⟨19961, 20473, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_151 :
    pcp062_odBoxOk 3
      ⟨20473, 20985, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_152 :
    pcp062_odBoxOk 3
      ⟨20985, 22009, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_153 :
    pcp062_odBoxOk 3
      ⟨22009, 23033, 1024, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_154 :
    pcp062_odBoxOk 3
      ⟨23033, 24057, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_155 :
    pcp062_odBoxOk 3
      ⟨24057, 25081, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_156 :
    pcp062_odBoxOk 3
      ⟨25081, 26105, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_157 :
    pcp062_odBoxOk 3
      ⟨26105, 27129, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_158 :
    pcp062_odBoxOk 3
      ⟨27129, 28153, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_159 :
    pcp062_odBoxOk 3
      ⟨28153, 29177, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_160 :
    pcp062_odBoxOk 3
      ⟨29177, 30201, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_161 :
    pcp062_odBoxOk 3
      ⟨30201, 31225, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_162 :
    pcp062_odBoxOk 3
      ⟨31225, 32249, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_163 :
    pcp062_odBoxOk 3
      ⟨32249, 33273, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_164 :
    pcp062_odBoxOk 3
      ⟨33273, 34297, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_165 :
    pcp062_odBoxOk 3
      ⟨34297, 36345, 1024, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_166 :
    pcp062_odBoxOk 3
      ⟨36345, 38393, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_167 :
    pcp062_odBoxOk 3
      ⟨38393, 40441, 1024, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_168 :
    pcp062_odBoxOk 3
      ⟨40441, 42489, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_169 :
    pcp062_odBoxOk 3
      ⟨42489, 44537, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_170 :
    pcp062_odBoxOk 3
      ⟨44537, 46585, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od3_s1_171 :
    pcp062_odBoxOk 3
      ⟨46585, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp062_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨4843, 4845, 1024, 50, 16, 1, false⟩, ⟨4845, 4849, 1024, 50, 16, 1, false⟩,
   ⟨4849, 4857, 1024, 44, 18, 2, false⟩, ⟨4857, 4865, 1024, 44, 16, 1, false⟩,
   ⟨4865, 4873, 1024, 44, 15, 1, false⟩, ⟨4873, 4881, 1024, 44, 14, 1, false⟩,
   ⟨4881, 4889, 1024, 44, 14, 1, false⟩, ⟨4889, 4897, 1024, 44, 14, 1, false⟩,
   ⟨4897, 4905, 1024, 44, 14, 1, false⟩, ⟨4905, 4921, 1024, 44, 15, 1, false⟩,
   ⟨4921, 4937, 1024, 44, 14, 1, false⟩, ⟨4937, 4953, 1024, 44, 14, 1, false⟩,
   ⟨4953, 4969, 1024, 44, 14, 1, false⟩, ⟨4969, 4985, 1024, 44, 13, 1, false⟩,
   ⟨4985, 5001, 1024, 44, 13, 1, false⟩, ⟨5001, 5017, 1024, 44, 13, 1, false⟩,
   ⟨5017, 5033, 1024, 44, 12, 1, false⟩, ⟨5033, 5049, 1024, 44, 12, 1, false⟩,
   ⟨5049, 5065, 1024, 44, 12, 1, false⟩, ⟨5065, 5081, 1024, 44, 12, 1, false⟩,
   ⟨5081, 5097, 1024, 44, 12, 1, false⟩, ⟨5097, 5113, 1024, 44, 12, 1, false⟩,
   ⟨5113, 5129, 1024, 44, 12, 1, false⟩, ⟨5129, 5161, 1024, 43, 14, 1, false⟩,
   ⟨5161, 5193, 1024, 43, 14, 1, false⟩, ⟨5193, 5225, 1024, 43, 13, 1, false⟩,
   ⟨5225, 5257, 1024, 43, 13, 1, false⟩, ⟨5257, 5289, 1024, 43, 13, 1, false⟩,
   ⟨5289, 5321, 1024, 43, 12, 1, false⟩, ⟨5321, 5353, 1024, 43, 12, 1, false⟩,
   ⟨5353, 5385, 1024, 43, 12, 1, false⟩, ⟨5385, 5417, 1024, 43, 12, 1, false⟩,
   ⟨5417, 5449, 1024, 43, 12, 1, false⟩, ⟨5449, 5481, 1024, 43, 12, 1, false⟩,
   ⟨5481, 5513, 1024, 43, 12, 1, false⟩, ⟨5513, 5545, 1024, 43, 12, 1, false⟩,
   ⟨5545, 5577, 1024, 43, 12, 1, false⟩, ⟨5577, 5609, 1024, 43, 12, 1, false⟩,
   ⟨5609, 5641, 1024, 43, 12, 1, false⟩, ⟨5641, 5673, 1024, 43, 12, 1, false⟩,
   ⟨5673, 5705, 1024, 43, 12, 1, false⟩, ⟨5705, 5737, 1024, 43, 13, 1, false⟩,
   ⟨5737, 5769, 1024, 43, 13, 1, false⟩, ⟨5769, 5801, 1024, 43, 13, 1, false⟩,
   ⟨5801, 5833, 1024, 43, 14, 1, false⟩, ⟨5833, 5849, 1024, 43, 12, 1, false⟩,
   ⟨5849, 5865, 1024, 43, 12, 1, false⟩, ⟨5865, 5881, 1024, 43, 12, 1, false⟩,
   ⟨5881, 5897, 1024, 43, 12, 1, false⟩, ⟨5897, 5913, 1024, 43, 12, 1, false⟩,
   ⟨5913, 5929, 1024, 43, 12, 1, false⟩, ⟨5929, 5945, 1024, 43, 12, 1, false⟩,
   ⟨5945, 5961, 1024, 43, 12, 1, false⟩, ⟨5961, 5977, 1024, 43, 12, 1, false⟩,
   ⟨5977, 5993, 1024, 43, 12, 1, false⟩, ⟨5993, 6009, 1024, 43, 13, 1, false⟩,
   ⟨6009, 6025, 1024, 43, 13, 1, false⟩, ⟨6025, 6041, 1024, 43, 13, 1, false⟩,
   ⟨6041, 6057, 1024, 43, 13, 1, false⟩, ⟨6057, 6073, 1024, 43, 14, 1, false⟩]
def pcp062_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨6073, 6089, 1024, 43, 14, 1, false⟩, ⟨6089, 6105, 1024, 43, 14, 1, false⟩,
   ⟨6105, 6121, 1024, 43, 14, 1, false⟩, ⟨6121, 6137, 1024, 43, 14, 1, false⟩,
   ⟨6137, 6153, 1024, 43, 14, 1, false⟩, ⟨6153, 6169, 1024, 42, 14, 1, false⟩,
   ⟨6169, 6185, 1024, 42, 14, 1, false⟩, ⟨6185, 6201, 1024, 42, 14, 1, false⟩,
   ⟨6201, 6217, 1024, 42, 14, 1, false⟩, ⟨6217, 6233, 1024, 42, 14, 1, false⟩,
   ⟨6233, 6249, 1024, 42, 14, 1, false⟩, ⟨6249, 6265, 1024, 42, 13, 1, false⟩,
   ⟨6265, 6281, 1024, 42, 13, 1, false⟩, ⟨6281, 6297, 1024, 42, 12, 1, false⟩,
   ⟨6297, 6313, 1024, 42, 12, 1, false⟩, ⟨6313, 6329, 1024, 42, 12, 1, false⟩,
   ⟨6329, 6345, 1024, 42, 12, 1, false⟩, ⟨6345, 6361, 1024, 42, 12, 1, false⟩,
   ⟨6361, 6377, 1024, 42, 12, 1, false⟩, ⟨6377, 6393, 1024, 42, 12, 1, false⟩,
   ⟨6393, 6425, 1024, 42, 14, 1, false⟩, ⟨6425, 6457, 1024, 42, 12, 1, false⟩,
   ⟨6457, 6489, 1024, 42, 12, 1, false⟩, ⟨6489, 6521, 1024, 42, 12, 1, false⟩,
   ⟨6521, 6553, 1024, 42, 11, 1, false⟩, ⟨6553, 6585, 1024, 42, 11, 1, false⟩,
   ⟨6585, 6617, 1024, 42, 11, 1, false⟩, ⟨6617, 6649, 1024, 42, 10, 1, false⟩,
   ⟨6649, 6681, 1024, 42, 10, 1, false⟩, ⟨6681, 6713, 1024, 42, 10, 1, false⟩,
   ⟨6713, 6745, 1024, 42, 10, 1, false⟩, ⟨6745, 6777, 1024, 42, 10, 1, false⟩,
   ⟨6777, 6841, 1024, 42, 12, 1, false⟩, ⟨6841, 6905, 1024, 42, 11, 1, false⟩,
   ⟨6905, 6969, 1024, 42, 10, 1, false⟩, ⟨6969, 7033, 1024, 42, 10, 1, false⟩,
   ⟨7033, 7097, 1024, 42, 10, 1, false⟩, ⟨7097, 7161, 1024, 42, 10, 1, false⟩,
   ⟨7161, 7225, 1024, 42, 9, 1, false⟩, ⟨7225, 7289, 1024, 41, 9, 1, false⟩,
   ⟨7289, 7353, 1024, 41, 9, 1, false⟩, ⟨7353, 7417, 1024, 41, 9, 1, false⟩,
   ⟨7417, 7481, 1024, 41, 8, 1, false⟩, ⟨7481, 7545, 1024, 41, 8, 1, false⟩,
   ⟨7545, 7609, 1024, 41, 8, 1, false⟩, ⟨7609, 7673, 1024, 41, 8, 1, false⟩,
   ⟨7673, 7801, 1024, 41, 11, 1, false⟩, ⟨7801, 7929, 1024, 41, 9, 1, false⟩,
   ⟨7929, 8057, 1024, 41, 9, 1, false⟩, ⟨8057, 8185, 1024, 41, 9, 1, false⟩,
   ⟨8185, 8313, 1024, 41, 8, 1, false⟩, ⟨8313, 8441, 1024, 40, 8, 1, false⟩,
   ⟨8441, 8569, 1024, 40, 8, 1, false⟩, ⟨8569, 8697, 1024, 40, 7, 1, false⟩,
   ⟨8697, 8825, 1024, 40, 7, 1, false⟩, ⟨8825, 8953, 1024, 40, 7, 1, false⟩,
   ⟨8953, 9081, 1024, 40, 7, 1, false⟩, ⟨9081, 9209, 1024, 40, 7, 1, false⟩,
   ⟨9209, 9337, 1024, 40, 7, 1, false⟩, ⟨9337, 9465, 1024, 39, 7, 1, false⟩]
def pcp062_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨9465, 9593, 1024, 39, 7, 1, false⟩, ⟨9593, 9721, 1024, 39, 6, 1, false⟩,
   ⟨9721, 9977, 1024, 39, 9, 1, false⟩, ⟨9977, 10233, 1024, 39, 8, 1, false⟩,
   ⟨10233, 10489, 1024, 39, 7, 1, false⟩, ⟨10489, 10745, 1024, 38, 7, 1, false⟩,
   ⟨10745, 11001, 1024, 38, 7, 1, false⟩, ⟨11001, 11257, 1024, 38, 7, 1, false⟩,
   ⟨11257, 11513, 1024, 38, 6, 1, false⟩, ⟨11513, 11769, 1024, 37, 6, 1, false⟩,
   ⟨11769, 12025, 1024, 37, 6, 1, false⟩, ⟨12025, 12281, 1024, 37, 6, 1, false⟩,
   ⟨12281, 12537, 1024, 37, 5, 1, false⟩, ⟨12537, 12793, 1024, 36, 5, 1, false⟩,
   ⟨12793, 13049, 1024, 36, 5, 1, false⟩, ⟨13049, 13305, 1024, 36, 5, 1, false⟩,
   ⟨13305, 13561, 1024, 36, 5, 1, false⟩, ⟨13561, 13817, 1024, 35, 5, 1, false⟩,
   ⟨13817, 14329, 1024, 35, 8, 1, false⟩, ⟨14329, 14841, 1024, 35, 7, 1, false⟩,
   ⟨14841, 15353, 1024, 34, 6, 1, false⟩, ⟨15353, 15865, 1024, 34, 6, 1, false⟩,
   ⟨15865, 16377, 1024, 33, 6, 1, false⟩, ⟨16377, 16889, 1024, 33, 8, 0, false⟩,
   ⟨16889, 17401, 1024, 32, 6, 0, false⟩, ⟨17401, 17913, 1024, 32, 6, 0, false⟩,
   ⟨17913, 18425, 1024, 31, 5, 0, false⟩, ⟨18425, 18937, 1024, 31, 5, 0, false⟩,
   ⟨18937, 19449, 1024, 30, 5, 0, false⟩, ⟨19449, 19961, 1024, 30, 5, 0, false⟩,
   ⟨19961, 20473, 1024, 29, 4, 0, false⟩, ⟨20473, 20985, 1024, 29, 4, 0, false⟩,
   ⟨20985, 22009, 1024, 28, 7, 1, false⟩, ⟨22009, 23033, 1024, 27, 7, 0, false⟩,
   ⟨23033, 24057, 1024, 26, 6, 0, false⟩, ⟨24057, 25081, 1024, 25, 5, 0, false⟩,
   ⟨25081, 26105, 1024, 24, 5, 0, false⟩, ⟨26105, 27129, 1024, 23, 5, 0, false⟩,
   ⟨27129, 28153, 1024, 22, 5, 0, false⟩, ⟨28153, 29177, 1024, 21, 5, 0, false⟩,
   ⟨29177, 30201, 1024, 20, 4, 0, false⟩, ⟨30201, 31225, 1024, 19, 4, 0, false⟩,
   ⟨31225, 32249, 1024, 18, 4, 0, false⟩, ⟨32249, 33273, 1024, 17, 4, 0, false⟩,
   ⟨33273, 34297, 1024, 16, 4, 0, false⟩, ⟨34297, 36345, 1024, 15, 7, 0, false⟩,
   ⟨36345, 38393, 1024, 13, 6, 0, false⟩, ⟨38393, 40441, 1024, 11, 6, 0, false⟩,
   ⟨40441, 42489, 1024, 9, 5, 0, false⟩, ⟨42489, 44537, 1024, 7, 5, 0, false⟩,
   ⟨44537, 46585, 1024, 5, 4, 0, false⟩, ⟨46585, 49152, 1024, 3, 3, 0, false⟩]
def pcp062_od3_s1_boxes : List OddFastBox :=
  pcp062_od3_s1_boxes_c0 ++ pcp062_od3_s1_boxes_c1 ++ pcp062_od3_s1_boxes_c2
private theorem pcp062_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 3 48 1 49152 1024
      6073 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 3 48 1 49152 1024
      4843 1024 (pcp062_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_59 <|
  hr
private theorem pcp062_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 3 48 1 49152 1024
      9465 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 3 48 1 49152 1024
      6073 1024 (pcp062_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_119 <|
  hr
private theorem pcp062_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 3 48 1 49152 1024
      9465 1024 pcp062_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_155 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_156 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_157 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_158 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_159 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_160 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_161 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_162 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_163 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_164 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_165 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_166 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_167 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_168 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_169 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_170 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od3_s1_171 <|
  checkOddSegFast_nil (by decide)
theorem pcp062_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 3 48 1 49152 1024
      4843 1024 pcp062_od3_s1_boxes = true :=
  pcp062_od3_s1_ok_s0 <|
  pcp062_od3_s1_ok_s1 <|
  pcp062_od3_s1_ok_last

theorem pcp062_od3_s1 :
    OnRect 2585 2592 6970 6980 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp062_alpha 48 1 3
        4843 1024 49152 1024) :=
  pcp062_oddSeg 3 4843 1024 (by decide) 49152 1024 (by decide)
    pcp062_od3_s1_boxes rfl pcp062_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
