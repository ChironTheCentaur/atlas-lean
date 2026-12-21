/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP074Core

/-!
# Parent Odd Continuum Chunk 3 for `[517/1000,324/625]x[557/400,697/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp074_od3_s0_0 :
    pcp074_odBoxOk 3
      ⟨256, 257, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_1 :
    pcp074_odBoxOk 3
      ⟨257, 259, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_2 :
    pcp074_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_3 :
    pcp074_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_4 :
    pcp074_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_5 :
    pcp074_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_6 :
    pcp074_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_7 :
    pcp074_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_8 :
    pcp074_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_9 :
    pcp074_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_10 :
    pcp074_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_11 :
    pcp074_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_12 :
    pcp074_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_13 :
    pcp074_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_14 :
    pcp074_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_15 :
    pcp074_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_16 :
    pcp074_odBoxOk 3
      ⟨284, 285, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_17 :
    pcp074_odBoxOk 3
      ⟨285, 286, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_18 :
    pcp074_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_19 :
    pcp074_odBoxOk 3
      ⟨287, 288, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_20 :
    pcp074_odBoxOk 3
      ⟨576, 577, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_21 :
    pcp074_odBoxOk 3
      ⟨577, 578, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_22 :
    pcp074_odBoxOk 3
      ⟨578, 579, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_23 :
    pcp074_odBoxOk 3
      ⟨1158, 1159, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_24 :
    pcp074_odBoxOk 3
      ⟨1159, 1160, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_25 :
    pcp074_odBoxOk 3
      ⟨1160, 1161, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_26 :
    pcp074_odBoxOk 3
      ⟨1161, 1162, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_27 :
    pcp074_odBoxOk 3
      ⟨2324, 2325, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s0_28 :
    pcp074_odBoxOk 3
      ⟨4650, 4651, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
def pcp074_od3_s0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 16, 4, true⟩, ⟨257, 259, 64, 44, 16, 1, true⟩,
   ⟨259, 261, 64, 44, 13, 1, true⟩, ⟨261, 263, 64, 44, 12, 1, true⟩,
   ⟨263, 265, 64, 44, 12, 1, true⟩, ⟨265, 267, 64, 44, 12, 1, true⟩,
   ⟨267, 269, 64, 44, 12, 1, true⟩, ⟨269, 271, 64, 44, 12, 1, true⟩,
   ⟨271, 273, 64, 44, 12, 1, true⟩, ⟨273, 275, 64, 44, 13, 1, true⟩,
   ⟨275, 277, 64, 44, 13, 1, true⟩, ⟨277, 279, 64, 44, 14, 1, true⟩,
   ⟨279, 281, 64, 44, 14, 1, true⟩, ⟨281, 282, 64, 44, 13, 1, true⟩,
   ⟨282, 283, 64, 44, 13, 1, true⟩, ⟨283, 284, 64, 44, 13, 1, true⟩,
   ⟨284, 285, 64, 44, 14, 1, true⟩, ⟨285, 286, 64, 44, 14, 1, true⟩,
   ⟨286, 287, 64, 44, 14, 1, true⟩, ⟨287, 288, 64, 44, 15, 1, true⟩,
   ⟨576, 577, 128, 44, 15, 1, false⟩, ⟨577, 578, 128, 44, 16, 1, false⟩,
   ⟨578, 579, 128, 44, 17, 1, false⟩, ⟨1158, 1159, 256, 50, 15, 1, false⟩,
   ⟨1159, 1160, 256, 50, 15, 1, false⟩, ⟨1160, 1161, 256, 50, 16, 1, false⟩,
   ⟨1161, 1162, 256, 50, 17, 1, false⟩, ⟨2324, 2325, 512, 50, 17, 1, false⟩,
   ⟨4650, 4651, 1024, 50, 17, 1, false⟩]
theorem pcp074_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 3 48 1 4651 1024 256 64 pcp074_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od3_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 3
        256 64 4651 1024) :=
  pcp074_oddSeg 3 256 64 (by decide) 4651 1024 (by decide)
    pcp074_od3_s0_boxes rfl pcp074_od3_s0_ok

theorem pcp074_od3_s1_0 :
    pcp074_odBoxOk 3
      ⟨4811, 4813, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_1 :
    pcp074_odBoxOk 3
      ⟨4813, 4817, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_2 :
    pcp074_odBoxOk 3
      ⟨4817, 4825, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_3 :
    pcp074_odBoxOk 3
      ⟨4825, 4833, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_4 :
    pcp074_odBoxOk 3
      ⟨4833, 4841, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_5 :
    pcp074_odBoxOk 3
      ⟨4841, 4849, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_6 :
    pcp074_odBoxOk 3
      ⟨4849, 4857, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_7 :
    pcp074_odBoxOk 3
      ⟨4857, 4865, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_8 :
    pcp074_odBoxOk 3
      ⟨4865, 4873, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_9 :
    pcp074_odBoxOk 3
      ⟨4873, 4889, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_10 :
    pcp074_odBoxOk 3
      ⟨4889, 4905, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_11 :
    pcp074_odBoxOk 3
      ⟨4905, 4921, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_12 :
    pcp074_odBoxOk 3
      ⟨4921, 4937, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_13 :
    pcp074_odBoxOk 3
      ⟨4937, 4953, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_14 :
    pcp074_odBoxOk 3
      ⟨4953, 4969, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_15 :
    pcp074_odBoxOk 3
      ⟨4969, 4985, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_16 :
    pcp074_odBoxOk 3
      ⟨4985, 5001, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_17 :
    pcp074_odBoxOk 3
      ⟨5001, 5017, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_18 :
    pcp074_odBoxOk 3
      ⟨5017, 5033, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_19 :
    pcp074_odBoxOk 3
      ⟨5033, 5049, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_20 :
    pcp074_odBoxOk 3
      ⟨5049, 5065, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_21 :
    pcp074_odBoxOk 3
      ⟨5065, 5081, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_22 :
    pcp074_odBoxOk 3
      ⟨5081, 5097, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_23 :
    pcp074_odBoxOk 3
      ⟨5097, 5113, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_24 :
    pcp074_odBoxOk 3
      ⟨5113, 5129, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_25 :
    pcp074_odBoxOk 3
      ⟨5129, 5145, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_26 :
    pcp074_odBoxOk 3
      ⟨5145, 5161, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_27 :
    pcp074_odBoxOk 3
      ⟨5161, 5177, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_28 :
    pcp074_odBoxOk 3
      ⟨5177, 5193, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_29 :
    pcp074_odBoxOk 3
      ⟨5193, 5225, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_30 :
    pcp074_odBoxOk 3
      ⟨5225, 5257, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_31 :
    pcp074_odBoxOk 3
      ⟨5257, 5289, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_32 :
    pcp074_odBoxOk 3
      ⟨5289, 5321, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_33 :
    pcp074_odBoxOk 3
      ⟨5321, 5353, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_34 :
    pcp074_odBoxOk 3
      ⟨5353, 5385, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_35 :
    pcp074_odBoxOk 3
      ⟨5385, 5417, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_36 :
    pcp074_odBoxOk 3
      ⟨5417, 5433, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_37 :
    pcp074_odBoxOk 3
      ⟨5433, 5449, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_38 :
    pcp074_odBoxOk 3
      ⟨5449, 5465, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_39 :
    pcp074_odBoxOk 3
      ⟨5465, 5481, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_40 :
    pcp074_odBoxOk 3
      ⟨5481, 5497, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_41 :
    pcp074_odBoxOk 3
      ⟨5497, 5513, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_42 :
    pcp074_odBoxOk 3
      ⟨5513, 5529, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_43 :
    pcp074_odBoxOk 3
      ⟨5529, 5545, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_44 :
    pcp074_odBoxOk 3
      ⟨5545, 5561, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_45 :
    pcp074_odBoxOk 3
      ⟨5561, 5577, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_46 :
    pcp074_odBoxOk 3
      ⟨5577, 5593, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_47 :
    pcp074_odBoxOk 3
      ⟨5593, 5609, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_48 :
    pcp074_odBoxOk 3
      ⟨5609, 5625, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_49 :
    pcp074_odBoxOk 3
      ⟨5625, 5641, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_50 :
    pcp074_odBoxOk 3
      ⟨5641, 5657, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_51 :
    pcp074_odBoxOk 3
      ⟨5657, 5673, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_52 :
    pcp074_odBoxOk 3
      ⟨5673, 5689, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_53 :
    pcp074_odBoxOk 3
      ⟨5689, 5705, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_54 :
    pcp074_odBoxOk 3
      ⟨5705, 5721, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_55 :
    pcp074_odBoxOk 3
      ⟨5721, 5737, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_56 :
    pcp074_odBoxOk 3
      ⟨5737, 5753, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_57 :
    pcp074_odBoxOk 3
      ⟨5753, 5769, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_58 :
    pcp074_odBoxOk 3
      ⟨5769, 5785, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_59 :
    pcp074_odBoxOk 3
      ⟨5785, 5801, 1024, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_60 :
    pcp074_odBoxOk 3
      ⟨5801, 5809, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_61 :
    pcp074_odBoxOk 3
      ⟨5809, 5817, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_62 :
    pcp074_odBoxOk 3
      ⟨5817, 5825, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_63 :
    pcp074_odBoxOk 3
      ⟨5825, 5833, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_64 :
    pcp074_odBoxOk 3
      ⟨5833, 5841, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_65 :
    pcp074_odBoxOk 3
      ⟨5841, 5849, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_66 :
    pcp074_odBoxOk 3
      ⟨5849, 5865, 1024, 43, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_67 :
    pcp074_odBoxOk 3
      ⟨5865, 5881, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_68 :
    pcp074_odBoxOk 3
      ⟨5881, 5897, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_69 :
    pcp074_odBoxOk 3
      ⟨5897, 5913, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_70 :
    pcp074_odBoxOk 3
      ⟨5913, 5929, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_71 :
    pcp074_odBoxOk 3
      ⟨5929, 5945, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_72 :
    pcp074_odBoxOk 3
      ⟨5945, 5961, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_73 :
    pcp074_odBoxOk 3
      ⟨5961, 5977, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_74 :
    pcp074_odBoxOk 3
      ⟨5977, 5993, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_75 :
    pcp074_odBoxOk 3
      ⟨5993, 6009, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_76 :
    pcp074_odBoxOk 3
      ⟨6009, 6025, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_77 :
    pcp074_odBoxOk 3
      ⟨6025, 6041, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_78 :
    pcp074_odBoxOk 3
      ⟨6041, 6057, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_79 :
    pcp074_odBoxOk 3
      ⟨6057, 6089, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_80 :
    pcp074_odBoxOk 3
      ⟨6089, 6121, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_81 :
    pcp074_odBoxOk 3
      ⟨6121, 6153, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_82 :
    pcp074_odBoxOk 3
      ⟨6153, 6185, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_83 :
    pcp074_odBoxOk 3
      ⟨6185, 6217, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_84 :
    pcp074_odBoxOk 3
      ⟨6217, 6249, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_85 :
    pcp074_odBoxOk 3
      ⟨6249, 6281, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_86 :
    pcp074_odBoxOk 3
      ⟨6281, 6313, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_87 :
    pcp074_odBoxOk 3
      ⟨6313, 6345, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_88 :
    pcp074_odBoxOk 3
      ⟨6345, 6377, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_89 :
    pcp074_odBoxOk 3
      ⟨6377, 6409, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_90 :
    pcp074_odBoxOk 3
      ⟨6409, 6473, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_91 :
    pcp074_odBoxOk 3
      ⟨6473, 6537, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_92 :
    pcp074_odBoxOk 3
      ⟨6537, 6601, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_93 :
    pcp074_odBoxOk 3
      ⟨6601, 6665, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_94 :
    pcp074_odBoxOk 3
      ⟨6665, 6729, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_95 :
    pcp074_odBoxOk 3
      ⟨6729, 6793, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_96 :
    pcp074_odBoxOk 3
      ⟨6793, 6857, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_97 :
    pcp074_odBoxOk 3
      ⟨6857, 6921, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_98 :
    pcp074_odBoxOk 3
      ⟨6921, 6985, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_99 :
    pcp074_odBoxOk 3
      ⟨6985, 7049, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_100 :
    pcp074_odBoxOk 3
      ⟨7049, 7113, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_101 :
    pcp074_odBoxOk 3
      ⟨7113, 7177, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_102 :
    pcp074_odBoxOk 3
      ⟨7177, 7241, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_103 :
    pcp074_odBoxOk 3
      ⟨7241, 7369, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_104 :
    pcp074_odBoxOk 3
      ⟨7369, 7497, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_105 :
    pcp074_odBoxOk 3
      ⟨7497, 7625, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_106 :
    pcp074_odBoxOk 3
      ⟨7625, 7753, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_107 :
    pcp074_odBoxOk 3
      ⟨7753, 7881, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_108 :
    pcp074_odBoxOk 3
      ⟨7881, 8009, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_109 :
    pcp074_odBoxOk 3
      ⟨8009, 8137, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_110 :
    pcp074_odBoxOk 3
      ⟨8137, 8265, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_111 :
    pcp074_odBoxOk 3
      ⟨8265, 8393, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_112 :
    pcp074_odBoxOk 3
      ⟨8393, 8521, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_113 :
    pcp074_odBoxOk 3
      ⟨8521, 8649, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_114 :
    pcp074_odBoxOk 3
      ⟨8649, 8777, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_115 :
    pcp074_odBoxOk 3
      ⟨8777, 8905, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_116 :
    pcp074_odBoxOk 3
      ⟨8905, 9033, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_117 :
    pcp074_odBoxOk 3
      ⟨9033, 9161, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_118 :
    pcp074_odBoxOk 3
      ⟨9161, 9289, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_119 :
    pcp074_odBoxOk 3
      ⟨9289, 9545, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_120 :
    pcp074_odBoxOk 3
      ⟨9545, 9801, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_121 :
    pcp074_odBoxOk 3
      ⟨9801, 10057, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_122 :
    pcp074_odBoxOk 3
      ⟨10057, 10313, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_123 :
    pcp074_odBoxOk 3
      ⟨10313, 10569, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_124 :
    pcp074_odBoxOk 3
      ⟨10569, 10825, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_125 :
    pcp074_odBoxOk 3
      ⟨10825, 11081, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_126 :
    pcp074_odBoxOk 3
      ⟨11081, 11337, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_127 :
    pcp074_odBoxOk 3
      ⟨11337, 11593, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_128 :
    pcp074_odBoxOk 3
      ⟨11593, 11849, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_129 :
    pcp074_odBoxOk 3
      ⟨11849, 12105, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_130 :
    pcp074_odBoxOk 3
      ⟨12105, 12361, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_131 :
    pcp074_odBoxOk 3
      ⟨12361, 12617, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_132 :
    pcp074_odBoxOk 3
      ⟨12617, 12873, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_133 :
    pcp074_odBoxOk 3
      ⟨12873, 13129, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_134 :
    pcp074_odBoxOk 3
      ⟨13129, 13385, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_135 :
    pcp074_odBoxOk 3
      ⟨13385, 13641, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_136 :
    pcp074_odBoxOk 3
      ⟨13641, 14153, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_137 :
    pcp074_odBoxOk 3
      ⟨14153, 14665, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_138 :
    pcp074_odBoxOk 3
      ⟨14665, 15177, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_139 :
    pcp074_odBoxOk 3
      ⟨15177, 15689, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_140 :
    pcp074_odBoxOk 3
      ⟨15689, 16201, 1024, 33, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_141 :
    pcp074_odBoxOk 3
      ⟨16201, 16713, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_142 :
    pcp074_odBoxOk 3
      ⟨16713, 17225, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_143 :
    pcp074_odBoxOk 3
      ⟨17225, 17737, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_144 :
    pcp074_odBoxOk 3
      ⟨17737, 18249, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_145 :
    pcp074_odBoxOk 3
      ⟨18249, 18761, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_146 :
    pcp074_odBoxOk 3
      ⟨18761, 19273, 1024, 30, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_147 :
    pcp074_odBoxOk 3
      ⟨19273, 19785, 1024, 30, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_148 :
    pcp074_odBoxOk 3
      ⟨19785, 20809, 1024, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_149 :
    pcp074_odBoxOk 3
      ⟨20809, 21833, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_150 :
    pcp074_odBoxOk 3
      ⟨21833, 22857, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_151 :
    pcp074_odBoxOk 3
      ⟨22857, 23881, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_152 :
    pcp074_odBoxOk 3
      ⟨23881, 24905, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_153 :
    pcp074_odBoxOk 3
      ⟨24905, 25929, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_154 :
    pcp074_odBoxOk 3
      ⟨25929, 26953, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_155 :
    pcp074_odBoxOk 3
      ⟨26953, 27977, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_156 :
    pcp074_odBoxOk 3
      ⟨27977, 29001, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_157 :
    pcp074_odBoxOk 3
      ⟨29001, 30025, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_158 :
    pcp074_odBoxOk 3
      ⟨30025, 32073, 1024, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_159 :
    pcp074_odBoxOk 3
      ⟨32073, 34121, 1024, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_160 :
    pcp074_odBoxOk 3
      ⟨34121, 36169, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_161 :
    pcp074_odBoxOk 3
      ⟨36169, 38217, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_162 :
    pcp074_odBoxOk 3
      ⟨38217, 40265, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_163 :
    pcp074_odBoxOk 3
      ⟨40265, 42313, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_164 :
    pcp074_odBoxOk 3
      ⟨42313, 44361, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_165 :
    pcp074_odBoxOk 3
      ⟨44361, 46409, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od3_s1_166 :
    pcp074_odBoxOk 3
      ⟨46409, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp074_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨4811, 4813, 1024, 50, 14, 1, false⟩, ⟨4813, 4817, 1024, 50, 15, 1, false⟩,
   ⟨4817, 4825, 1024, 44, 16, 1, false⟩, ⟨4825, 4833, 1024, 44, 15, 1, false⟩,
   ⟨4833, 4841, 1024, 44, 14, 1, false⟩, ⟨4841, 4849, 1024, 44, 14, 1, false⟩,
   ⟨4849, 4857, 1024, 44, 14, 1, false⟩, ⟨4857, 4865, 1024, 44, 14, 1, false⟩,
   ⟨4865, 4873, 1024, 44, 14, 1, false⟩, ⟨4873, 4889, 1024, 44, 16, 1, false⟩,
   ⟨4889, 4905, 1024, 44, 14, 1, false⟩, ⟨4905, 4921, 1024, 44, 14, 1, false⟩,
   ⟨4921, 4937, 1024, 44, 14, 1, false⟩, ⟨4937, 4953, 1024, 44, 14, 1, false⟩,
   ⟨4953, 4969, 1024, 44, 13, 1, false⟩, ⟨4969, 4985, 1024, 44, 13, 1, false⟩,
   ⟨4985, 5001, 1024, 44, 13, 1, false⟩, ⟨5001, 5017, 1024, 44, 13, 1, false⟩,
   ⟨5017, 5033, 1024, 44, 12, 1, false⟩, ⟨5033, 5049, 1024, 44, 12, 1, false⟩,
   ⟨5049, 5065, 1024, 44, 12, 1, false⟩, ⟨5065, 5081, 1024, 44, 12, 1, false⟩,
   ⟨5081, 5097, 1024, 44, 12, 1, false⟩, ⟨5097, 5113, 1024, 44, 12, 1, false⟩,
   ⟨5113, 5129, 1024, 44, 12, 1, false⟩, ⟨5129, 5145, 1024, 43, 12, 1, false⟩,
   ⟨5145, 5161, 1024, 43, 12, 1, false⟩, ⟨5161, 5177, 1024, 43, 12, 1, false⟩,
   ⟨5177, 5193, 1024, 43, 12, 1, false⟩, ⟨5193, 5225, 1024, 43, 14, 1, false⟩,
   ⟨5225, 5257, 1024, 43, 14, 1, false⟩, ⟨5257, 5289, 1024, 43, 14, 1, false⟩,
   ⟨5289, 5321, 1024, 43, 14, 1, false⟩, ⟨5321, 5353, 1024, 43, 14, 1, false⟩,
   ⟨5353, 5385, 1024, 43, 14, 1, false⟩, ⟨5385, 5417, 1024, 43, 14, 1, false⟩,
   ⟨5417, 5433, 1024, 43, 12, 1, false⟩, ⟨5433, 5449, 1024, 43, 12, 1, false⟩,
   ⟨5449, 5465, 1024, 43, 12, 1, false⟩, ⟨5465, 5481, 1024, 43, 12, 1, false⟩,
   ⟨5481, 5497, 1024, 43, 12, 1, false⟩, ⟨5497, 5513, 1024, 43, 12, 1, false⟩,
   ⟨5513, 5529, 1024, 43, 12, 1, false⟩, ⟨5529, 5545, 1024, 43, 12, 1, false⟩,
   ⟨5545, 5561, 1024, 43, 12, 1, false⟩, ⟨5561, 5577, 1024, 43, 12, 1, false⟩,
   ⟨5577, 5593, 1024, 43, 12, 1, false⟩, ⟨5593, 5609, 1024, 43, 12, 1, false⟩,
   ⟨5609, 5625, 1024, 43, 12, 1, false⟩, ⟨5625, 5641, 1024, 43, 12, 1, false⟩,
   ⟨5641, 5657, 1024, 43, 13, 1, false⟩, ⟨5657, 5673, 1024, 43, 13, 1, false⟩,
   ⟨5673, 5689, 1024, 43, 13, 1, false⟩, ⟨5689, 5705, 1024, 43, 13, 1, false⟩,
   ⟨5705, 5721, 1024, 43, 14, 1, false⟩, ⟨5721, 5737, 1024, 43, 14, 1, false⟩,
   ⟨5737, 5753, 1024, 43, 14, 1, false⟩, ⟨5753, 5769, 1024, 43, 14, 1, false⟩,
   ⟨5769, 5785, 1024, 43, 15, 1, false⟩, ⟨5785, 5801, 1024, 43, 16, 1, false⟩]
def pcp074_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨5801, 5809, 1024, 43, 13, 1, false⟩, ⟨5809, 5817, 1024, 43, 13, 1, false⟩,
   ⟨5817, 5825, 1024, 43, 13, 1, false⟩, ⟨5825, 5833, 1024, 43, 13, 1, false⟩,
   ⟨5833, 5841, 1024, 43, 13, 1, false⟩, ⟨5841, 5849, 1024, 43, 13, 1, false⟩,
   ⟨5849, 5865, 1024, 43, 17, 1, false⟩, ⟨5865, 5881, 1024, 43, 15, 1, false⟩,
   ⟨5881, 5897, 1024, 43, 14, 1, false⟩, ⟨5897, 5913, 1024, 43, 14, 1, false⟩,
   ⟨5913, 5929, 1024, 43, 14, 1, false⟩, ⟨5929, 5945, 1024, 43, 13, 1, false⟩,
   ⟨5945, 5961, 1024, 43, 13, 1, false⟩, ⟨5961, 5977, 1024, 43, 12, 1, false⟩,
   ⟨5977, 5993, 1024, 43, 12, 1, false⟩, ⟨5993, 6009, 1024, 43, 12, 1, false⟩,
   ⟨6009, 6025, 1024, 43, 12, 1, false⟩, ⟨6025, 6041, 1024, 43, 12, 1, false⟩,
   ⟨6041, 6057, 1024, 43, 12, 1, false⟩, ⟨6057, 6089, 1024, 43, 14, 1, false⟩,
   ⟨6089, 6121, 1024, 43, 12, 1, false⟩, ⟨6121, 6153, 1024, 43, 12, 1, false⟩,
   ⟨6153, 6185, 1024, 42, 12, 1, false⟩, ⟨6185, 6217, 1024, 42, 11, 1, false⟩,
   ⟨6217, 6249, 1024, 42, 11, 1, false⟩, ⟨6249, 6281, 1024, 42, 11, 1, false⟩,
   ⟨6281, 6313, 1024, 42, 10, 1, false⟩, ⟨6313, 6345, 1024, 42, 10, 1, false⟩,
   ⟨6345, 6377, 1024, 42, 10, 1, false⟩, ⟨6377, 6409, 1024, 42, 10, 1, false⟩,
   ⟨6409, 6473, 1024, 42, 13, 1, false⟩, ⟨6473, 6537, 1024, 42, 11, 1, false⟩,
   ⟨6537, 6601, 1024, 42, 10, 1, false⟩, ⟨6601, 6665, 1024, 42, 10, 1, false⟩,
   ⟨6665, 6729, 1024, 42, 10, 1, false⟩, ⟨6729, 6793, 1024, 42, 9, 1, false⟩,
   ⟨6793, 6857, 1024, 42, 9, 1, false⟩, ⟨6857, 6921, 1024, 42, 9, 1, false⟩,
   ⟨6921, 6985, 1024, 42, 9, 1, false⟩, ⟨6985, 7049, 1024, 42, 9, 1, false⟩,
   ⟨7049, 7113, 1024, 42, 8, 1, false⟩, ⟨7113, 7177, 1024, 42, 8, 1, false⟩,
   ⟨7177, 7241, 1024, 41, 8, 1, false⟩, ⟨7241, 7369, 1024, 41, 11, 1, false⟩,
   ⟨7369, 7497, 1024, 41, 9, 1, false⟩, ⟨7497, 7625, 1024, 41, 9, 1, false⟩,
   ⟨7625, 7753, 1024, 41, 9, 1, false⟩, ⟨7753, 7881, 1024, 41, 8, 1, false⟩,
   ⟨7881, 8009, 1024, 41, 8, 1, false⟩, ⟨8009, 8137, 1024, 41, 8, 1, false⟩,
   ⟨8137, 8265, 1024, 41, 7, 1, false⟩, ⟨8265, 8393, 1024, 40, 7, 1, false⟩,
   ⟨8393, 8521, 1024, 40, 7, 1, false⟩, ⟨8521, 8649, 1024, 40, 7, 1, false⟩,
   ⟨8649, 8777, 1024, 40, 7, 1, false⟩, ⟨8777, 8905, 1024, 40, 7, 1, false⟩,
   ⟨8905, 9033, 1024, 40, 7, 1, false⟩, ⟨9033, 9161, 1024, 40, 7, 1, false⟩,
   ⟨9161, 9289, 1024, 40, 6, 1, false⟩, ⟨9289, 9545, 1024, 39, 9, 1, false⟩]
def pcp074_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨9545, 9801, 1024, 39, 8, 1, false⟩, ⟨9801, 10057, 1024, 39, 7, 1, false⟩,
   ⟨10057, 10313, 1024, 39, 7, 1, false⟩, ⟨10313, 10569, 1024, 38, 7, 1, false⟩,
   ⟨10569, 10825, 1024, 38, 7, 1, false⟩, ⟨10825, 11081, 1024, 38, 7, 1, false⟩,
   ⟨11081, 11337, 1024, 38, 6, 1, false⟩, ⟨11337, 11593, 1024, 37, 6, 1, false⟩,
   ⟨11593, 11849, 1024, 37, 6, 1, false⟩, ⟨11849, 12105, 1024, 37, 6, 1, false⟩,
   ⟨12105, 12361, 1024, 37, 5, 1, false⟩, ⟨12361, 12617, 1024, 36, 5, 1, false⟩,
   ⟨12617, 12873, 1024, 36, 5, 1, false⟩, ⟨12873, 13129, 1024, 36, 5, 1, false⟩,
   ⟨13129, 13385, 1024, 36, 5, 1, false⟩, ⟨13385, 13641, 1024, 35, 5, 1, false⟩,
   ⟨13641, 14153, 1024, 35, 8, 1, false⟩, ⟨14153, 14665, 1024, 35, 7, 1, false⟩,
   ⟨14665, 15177, 1024, 34, 6, 1, false⟩, ⟨15177, 15689, 1024, 34, 6, 1, false⟩,
   ⟨15689, 16201, 1024, 33, 7, 0, false⟩, ⟨16201, 16713, 1024, 33, 6, 0, false⟩,
   ⟨16713, 17225, 1024, 32, 5, 0, false⟩, ⟨17225, 17737, 1024, 32, 5, 0, false⟩,
   ⟨17737, 18249, 1024, 31, 5, 0, false⟩, ⟨18249, 18761, 1024, 31, 5, 0, false⟩,
   ⟨18761, 19273, 1024, 30, 4, 0, false⟩, ⟨19273, 19785, 1024, 30, 4, 0, false⟩,
   ⟨19785, 20809, 1024, 29, 8, 1, false⟩, ⟨20809, 21833, 1024, 28, 6, 0, false⟩,
   ⟨21833, 22857, 1024, 27, 5, 0, false⟩, ⟨22857, 23881, 1024, 26, 5, 0, false⟩,
   ⟨23881, 24905, 1024, 25, 5, 0, false⟩, ⟨24905, 25929, 1024, 24, 5, 0, false⟩,
   ⟨25929, 26953, 1024, 23, 4, 0, false⟩, ⟨26953, 27977, 1024, 22, 4, 0, false⟩,
   ⟨27977, 29001, 1024, 21, 4, 0, false⟩, ⟨29001, 30025, 1024, 20, 4, 0, false⟩,
   ⟨30025, 32073, 1024, 19, 7, 0, false⟩, ⟨32073, 34121, 1024, 17, 6, 0, false⟩,
   ⟨34121, 36169, 1024, 15, 5, 0, false⟩, ⟨36169, 38217, 1024, 13, 5, 0, false⟩,
   ⟨38217, 40265, 1024, 11, 5, 0, false⟩, ⟨40265, 42313, 1024, 9, 4, 0, false⟩,
   ⟨42313, 44361, 1024, 7, 4, 0, false⟩, ⟨44361, 46409, 1024, 5, 4, 0, false⟩,
   ⟨46409, 49152, 1024, 3, 3, 0, false⟩]
def pcp074_od3_s1_boxes : List OddFastBox :=
  pcp074_od3_s1_boxes_c0 ++ pcp074_od3_s1_boxes_c1 ++ pcp074_od3_s1_boxes_c2
private theorem pcp074_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 3 48 1 49152 1024
      5801 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 3 48 1 49152 1024
      4811 1024 (pcp074_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_59 <|
  hr
private theorem pcp074_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 3 48 1 49152 1024
      9545 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 3 48 1 49152 1024
      5801 1024 (pcp074_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_119 <|
  hr
private theorem pcp074_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 3 48 1 49152 1024
      9545 1024 pcp074_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_155 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_156 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_157 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_158 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_159 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_160 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_161 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_162 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_163 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_164 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_165 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od3_s1_166 <|
  checkOddSegFast_nil (by decide)
theorem pcp074_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 3 48 1 49152 1024
      4811 1024 pcp074_od3_s1_boxes = true :=
  pcp074_od3_s1_ok_s0 <|
  pcp074_od3_s1_ok_s1 <|
  pcp074_od3_s1_ok_last

theorem pcp074_od3_s1 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 3
        4811 1024 49152 1024) :=
  pcp074_oddSeg 3 4811 1024 (by decide) 49152 1024 (by decide)
    pcp074_od3_s1_boxes rfl pcp074_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
