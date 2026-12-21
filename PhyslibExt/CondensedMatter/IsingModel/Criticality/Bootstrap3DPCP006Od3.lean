/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP006Core

/-!
# Parent Odd Continuum Chunk 3 for `[103/200,517/1000]x[139/100,557/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp006_od3_s0_0 :
    pcp006_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_1 :
    pcp006_odBoxOk 3
      ⟨257, 259, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_2 :
    pcp006_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_3 :
    pcp006_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_4 :
    pcp006_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_5 :
    pcp006_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_6 :
    pcp006_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_7 :
    pcp006_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_8 :
    pcp006_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_9 :
    pcp006_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_10 :
    pcp006_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_11 :
    pcp006_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_12 :
    pcp006_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_13 :
    pcp006_odBoxOk 3
      ⟨281, 283, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_14 :
    pcp006_odBoxOk 3
      ⟨283, 284, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_15 :
    pcp006_odBoxOk 3
      ⟨284, 285, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_16 :
    pcp006_odBoxOk 3
      ⟨285, 286, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_17 :
    pcp006_odBoxOk 3
      ⟨286, 287, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_18 :
    pcp006_odBoxOk 3
      ⟨287, 288, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_19 :
    pcp006_odBoxOk 3
      ⟨2304, 2305, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s0_20 :
    pcp006_odBoxOk 3
      ⟨4610, 4611, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
def pcp006_od3_s0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 15, 4, true⟩, ⟨257, 259, 64, 44, 16, 1, true⟩,
   ⟨259, 261, 64, 44, 13, 1, true⟩, ⟨261, 263, 64, 44, 12, 1, true⟩,
   ⟨263, 265, 64, 44, 12, 1, true⟩, ⟨265, 267, 64, 44, 12, 1, true⟩,
   ⟨267, 269, 64, 44, 12, 1, true⟩, ⟨269, 271, 64, 44, 12, 1, true⟩,
   ⟨271, 273, 64, 44, 12, 1, true⟩, ⟨273, 275, 64, 44, 13, 1, true⟩,
   ⟨275, 277, 64, 44, 13, 1, true⟩, ⟨277, 279, 64, 44, 14, 1, true⟩,
   ⟨279, 281, 64, 44, 14, 1, true⟩, ⟨281, 283, 64, 44, 14, 4, true⟩,
   ⟨283, 284, 64, 44, 14, 1, true⟩, ⟨284, 285, 64, 44, 14, 1, true⟩,
   ⟨285, 286, 64, 44, 14, 1, true⟩, ⟨286, 287, 64, 44, 16, 1, true⟩,
   ⟨287, 288, 64, 44, 16, 4, true⟩, ⟨2304, 2305, 512, 50, 16, 1, false⟩,
   ⟨4610, 4611, 1024, 50, 18, 1, false⟩]
theorem pcp006_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 3 48 1 4611 1024 256 64 pcp006_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od3_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 3
        256 64 4611 1024) :=
  pcp006_oddSeg 3 256 64 (by decide) 4611 1024 (by decide)
    pcp006_od3_s0_boxes rfl pcp006_od3_s0_ok

theorem pcp006_od3_s1_0 :
    pcp006_odBoxOk 3
      ⟨4883, 4885, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_1 :
    pcp006_odBoxOk 3
      ⟨4885, 4889, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_2 :
    pcp006_odBoxOk 3
      ⟨4889, 4897, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_3 :
    pcp006_odBoxOk 3
      ⟨4897, 4905, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_4 :
    pcp006_odBoxOk 3
      ⟨4905, 4913, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_5 :
    pcp006_odBoxOk 3
      ⟨4913, 4921, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_6 :
    pcp006_odBoxOk 3
      ⟨4921, 4937, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_7 :
    pcp006_odBoxOk 3
      ⟨4937, 4953, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_8 :
    pcp006_odBoxOk 3
      ⟨4953, 4969, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_9 :
    pcp006_odBoxOk 3
      ⟨4969, 4985, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_10 :
    pcp006_odBoxOk 3
      ⟨4985, 5001, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_11 :
    pcp006_odBoxOk 3
      ⟨5001, 5017, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_12 :
    pcp006_odBoxOk 3
      ⟨5017, 5033, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_13 :
    pcp006_odBoxOk 3
      ⟨5033, 5049, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_14 :
    pcp006_odBoxOk 3
      ⟨5049, 5065, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_15 :
    pcp006_odBoxOk 3
      ⟨5065, 5081, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_16 :
    pcp006_odBoxOk 3
      ⟨5081, 5097, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_17 :
    pcp006_odBoxOk 3
      ⟨5097, 5129, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_18 :
    pcp006_odBoxOk 3
      ⟨5129, 5161, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_19 :
    pcp006_odBoxOk 3
      ⟨5161, 5193, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_20 :
    pcp006_odBoxOk 3
      ⟨5193, 5225, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_21 :
    pcp006_odBoxOk 3
      ⟨5225, 5257, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_22 :
    pcp006_odBoxOk 3
      ⟨5257, 5289, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_23 :
    pcp006_odBoxOk 3
      ⟨5289, 5321, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_24 :
    pcp006_odBoxOk 3
      ⟨5321, 5353, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_25 :
    pcp006_odBoxOk 3
      ⟨5353, 5385, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_26 :
    pcp006_odBoxOk 3
      ⟨5385, 5417, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_27 :
    pcp006_odBoxOk 3
      ⟨5417, 5449, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_28 :
    pcp006_odBoxOk 3
      ⟨5449, 5481, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_29 :
    pcp006_odBoxOk 3
      ⟨5481, 5513, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_30 :
    pcp006_odBoxOk 3
      ⟨5513, 5545, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_31 :
    pcp006_odBoxOk 3
      ⟨5545, 5577, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_32 :
    pcp006_odBoxOk 3
      ⟨5577, 5609, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_33 :
    pcp006_odBoxOk 3
      ⟨5609, 5641, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_34 :
    pcp006_odBoxOk 3
      ⟨5641, 5673, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_35 :
    pcp006_odBoxOk 3
      ⟨5673, 5705, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_36 :
    pcp006_odBoxOk 3
      ⟨5705, 5737, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_37 :
    pcp006_odBoxOk 3
      ⟨5737, 5769, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_38 :
    pcp006_odBoxOk 3
      ⟨5769, 5801, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_39 :
    pcp006_odBoxOk 3
      ⟨5801, 5833, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_40 :
    pcp006_odBoxOk 3
      ⟨5833, 5865, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_41 :
    pcp006_odBoxOk 3
      ⟨5865, 5881, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_42 :
    pcp006_odBoxOk 3
      ⟨5881, 5897, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_43 :
    pcp006_odBoxOk 3
      ⟨5897, 5913, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_44 :
    pcp006_odBoxOk 3
      ⟨5913, 5929, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_45 :
    pcp006_odBoxOk 3
      ⟨5929, 5945, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_46 :
    pcp006_odBoxOk 3
      ⟨5945, 5961, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_47 :
    pcp006_odBoxOk 3
      ⟨5961, 5977, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_48 :
    pcp006_odBoxOk 3
      ⟨5977, 5993, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_49 :
    pcp006_odBoxOk 3
      ⟨5993, 6009, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_50 :
    pcp006_odBoxOk 3
      ⟨6009, 6025, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_51 :
    pcp006_odBoxOk 3
      ⟨6025, 6041, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_52 :
    pcp006_odBoxOk 3
      ⟨6041, 6049, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_53 :
    pcp006_odBoxOk 3
      ⟨6049, 6057, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_54 :
    pcp006_odBoxOk 3
      ⟨6057, 6065, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_55 :
    pcp006_odBoxOk 3
      ⟨6065, 6073, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_56 :
    pcp006_odBoxOk 3
      ⟨6073, 6081, 1024, 43, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_57 :
    pcp006_odBoxOk 3
      ⟨6081, 6085, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_58 :
    pcp006_odBoxOk 3
      ⟨6085, 6087, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s1_59 :
    pcp006_odBoxOk 3
      ⟨6087, 6089, 1024, 49, 18, 2, false⟩ = true := by
  decide +kernel
def pcp006_od3_s1_boxes : List OddFastBox :=
  [⟨4883, 4885, 1024, 50, 16, 1, false⟩, ⟨4885, 4889, 1024, 50, 16, 1, false⟩,
   ⟨4889, 4897, 1024, 44, 16, 1, false⟩, ⟨4897, 4905, 1024, 44, 15, 1, false⟩,
   ⟨4905, 4913, 1024, 44, 14, 1, false⟩, ⟨4913, 4921, 1024, 44, 14, 1, false⟩,
   ⟨4921, 4937, 1024, 44, 16, 1, false⟩, ⟨4937, 4953, 1024, 44, 14, 1, false⟩,
   ⟨4953, 4969, 1024, 44, 14, 1, false⟩, ⟨4969, 4985, 1024, 44, 14, 1, false⟩,
   ⟨4985, 5001, 1024, 44, 13, 1, false⟩, ⟨5001, 5017, 1024, 44, 13, 1, false⟩,
   ⟨5017, 5033, 1024, 44, 13, 1, false⟩, ⟨5033, 5049, 1024, 44, 12, 1, false⟩,
   ⟨5049, 5065, 1024, 44, 12, 1, false⟩, ⟨5065, 5081, 1024, 44, 12, 1, false⟩,
   ⟨5081, 5097, 1024, 44, 12, 1, false⟩, ⟨5097, 5129, 1024, 44, 15, 1, false⟩,
   ⟨5129, 5161, 1024, 43, 14, 1, false⟩, ⟨5161, 5193, 1024, 43, 13, 1, false⟩,
   ⟨5193, 5225, 1024, 43, 13, 1, false⟩, ⟨5225, 5257, 1024, 43, 12, 1, false⟩,
   ⟨5257, 5289, 1024, 43, 12, 1, false⟩, ⟨5289, 5321, 1024, 43, 12, 1, false⟩,
   ⟨5321, 5353, 1024, 43, 12, 1, false⟩, ⟨5353, 5385, 1024, 43, 12, 1, false⟩,
   ⟨5385, 5417, 1024, 43, 12, 1, false⟩, ⟨5417, 5449, 1024, 43, 12, 1, false⟩,
   ⟨5449, 5481, 1024, 43, 12, 1, false⟩, ⟨5481, 5513, 1024, 43, 12, 1, false⟩,
   ⟨5513, 5545, 1024, 43, 12, 1, false⟩, ⟨5545, 5577, 1024, 43, 12, 1, false⟩,
   ⟨5577, 5609, 1024, 43, 12, 1, false⟩, ⟨5609, 5641, 1024, 43, 12, 1, false⟩,
   ⟨5641, 5673, 1024, 43, 12, 1, false⟩, ⟨5673, 5705, 1024, 43, 12, 1, false⟩,
   ⟨5705, 5737, 1024, 43, 12, 1, false⟩, ⟨5737, 5769, 1024, 43, 12, 1, false⟩,
   ⟨5769, 5801, 1024, 43, 13, 1, false⟩, ⟨5801, 5833, 1024, 43, 14, 1, false⟩,
   ⟨5833, 5865, 1024, 43, 14, 1, false⟩, ⟨5865, 5881, 1024, 43, 12, 1, false⟩,
   ⟨5881, 5897, 1024, 43, 12, 1, false⟩, ⟨5897, 5913, 1024, 43, 12, 1, false⟩,
   ⟨5913, 5929, 1024, 43, 12, 1, false⟩, ⟨5929, 5945, 1024, 43, 12, 1, false⟩,
   ⟨5945, 5961, 1024, 43, 12, 1, false⟩, ⟨5961, 5977, 1024, 43, 13, 1, false⟩,
   ⟨5977, 5993, 1024, 43, 13, 1, false⟩, ⟨5993, 6009, 1024, 43, 14, 1, false⟩,
   ⟨6009, 6025, 1024, 43, 14, 1, false⟩, ⟨6025, 6041, 1024, 43, 15, 1, false⟩,
   ⟨6041, 6049, 1024, 43, 14, 1, false⟩, ⟨6049, 6057, 1024, 43, 14, 1, false⟩,
   ⟨6057, 6065, 1024, 43, 14, 1, false⟩, ⟨6065, 6073, 1024, 43, 15, 1, false⟩,
   ⟨6073, 6081, 1024, 43, 17, 1, false⟩, ⟨6081, 6085, 1024, 49, 16, 1, false⟩,
   ⟨6085, 6087, 1024, 49, 16, 1, false⟩, ⟨6087, 6089, 1024, 49, 18, 2, false⟩]
theorem pcp006_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 3 48 1 6089 1024 4883 1024 pcp006_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s1_59 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od3_s1 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 3
        4883 1024 6089 1024) :=
  pcp006_oddSeg 3 4883 1024 (by decide) 6089 1024 (by decide)
    pcp006_od3_s1_boxes rfl pcp006_od3_s1_ok

theorem pcp006_od3_s2_0 :
    pcp006_odBoxOk 3
      ⟨6249, 6253, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_1 :
    pcp006_odBoxOk 3
      ⟨6253, 6261, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_2 :
    pcp006_odBoxOk 3
      ⟨6261, 6269, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_3 :
    pcp006_odBoxOk 3
      ⟨6269, 6277, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_4 :
    pcp006_odBoxOk 3
      ⟨6277, 6293, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_5 :
    pcp006_odBoxOk 3
      ⟨6293, 6309, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_6 :
    pcp006_odBoxOk 3
      ⟨6309, 6325, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_7 :
    pcp006_odBoxOk 3
      ⟨6325, 6341, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_8 :
    pcp006_odBoxOk 3
      ⟨6341, 6357, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_9 :
    pcp006_odBoxOk 3
      ⟨6357, 6373, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_10 :
    pcp006_odBoxOk 3
      ⟨6373, 6389, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_11 :
    pcp006_odBoxOk 3
      ⟨6389, 6421, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_12 :
    pcp006_odBoxOk 3
      ⟨6421, 6453, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_13 :
    pcp006_odBoxOk 3
      ⟨6453, 6485, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_14 :
    pcp006_odBoxOk 3
      ⟨6485, 6517, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_15 :
    pcp006_odBoxOk 3
      ⟨6517, 6549, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_16 :
    pcp006_odBoxOk 3
      ⟨6549, 6581, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_17 :
    pcp006_odBoxOk 3
      ⟨6581, 6613, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_18 :
    pcp006_odBoxOk 3
      ⟨6613, 6645, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_19 :
    pcp006_odBoxOk 3
      ⟨6645, 6677, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_20 :
    pcp006_odBoxOk 3
      ⟨6677, 6709, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_21 :
    pcp006_odBoxOk 3
      ⟨6709, 6773, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_22 :
    pcp006_odBoxOk 3
      ⟨6773, 6837, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_23 :
    pcp006_odBoxOk 3
      ⟨6837, 6901, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_24 :
    pcp006_odBoxOk 3
      ⟨6901, 6965, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_25 :
    pcp006_odBoxOk 3
      ⟨6965, 7029, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_26 :
    pcp006_odBoxOk 3
      ⟨7029, 7093, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_27 :
    pcp006_odBoxOk 3
      ⟨7093, 7157, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_28 :
    pcp006_odBoxOk 3
      ⟨7157, 7221, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_29 :
    pcp006_odBoxOk 3
      ⟨7221, 7285, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_30 :
    pcp006_odBoxOk 3
      ⟨7285, 7349, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_31 :
    pcp006_odBoxOk 3
      ⟨7349, 7413, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_32 :
    pcp006_odBoxOk 3
      ⟨7413, 7477, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_33 :
    pcp006_odBoxOk 3
      ⟨7477, 7541, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_34 :
    pcp006_odBoxOk 3
      ⟨7541, 7669, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_35 :
    pcp006_odBoxOk 3
      ⟨7669, 7797, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_36 :
    pcp006_odBoxOk 3
      ⟨7797, 7925, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_37 :
    pcp006_odBoxOk 3
      ⟨7925, 8053, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_38 :
    pcp006_odBoxOk 3
      ⟨8053, 8181, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_39 :
    pcp006_odBoxOk 3
      ⟨8181, 8309, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_40 :
    pcp006_odBoxOk 3
      ⟨8309, 8437, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_41 :
    pcp006_odBoxOk 3
      ⟨8437, 8565, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_42 :
    pcp006_odBoxOk 3
      ⟨8565, 8693, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_43 :
    pcp006_odBoxOk 3
      ⟨8693, 8821, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_44 :
    pcp006_odBoxOk 3
      ⟨8821, 8949, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_45 :
    pcp006_odBoxOk 3
      ⟨8949, 9077, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_46 :
    pcp006_odBoxOk 3
      ⟨9077, 9205, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_47 :
    pcp006_odBoxOk 3
      ⟨9205, 9333, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_48 :
    pcp006_odBoxOk 3
      ⟨9333, 9461, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_49 :
    pcp006_odBoxOk 3
      ⟨9461, 9717, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_50 :
    pcp006_odBoxOk 3
      ⟨9717, 9973, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_51 :
    pcp006_odBoxOk 3
      ⟨9973, 10229, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_52 :
    pcp006_odBoxOk 3
      ⟨10229, 10485, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_53 :
    pcp006_odBoxOk 3
      ⟨10485, 10741, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_54 :
    pcp006_odBoxOk 3
      ⟨10741, 10997, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_55 :
    pcp006_odBoxOk 3
      ⟨10997, 11253, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_56 :
    pcp006_odBoxOk 3
      ⟨11253, 11509, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_57 :
    pcp006_odBoxOk 3
      ⟨11509, 11765, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_58 :
    pcp006_odBoxOk 3
      ⟨11765, 12021, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_59 :
    pcp006_odBoxOk 3
      ⟨12021, 12277, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_60 :
    pcp006_odBoxOk 3
      ⟨12277, 12533, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_61 :
    pcp006_odBoxOk 3
      ⟨12533, 12789, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_62 :
    pcp006_odBoxOk 3
      ⟨12789, 13045, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_63 :
    pcp006_odBoxOk 3
      ⟨13045, 13301, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_64 :
    pcp006_odBoxOk 3
      ⟨13301, 13557, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_65 :
    pcp006_odBoxOk 3
      ⟨13557, 13813, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_66 :
    pcp006_odBoxOk 3
      ⟨13813, 14325, 1024, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_67 :
    pcp006_odBoxOk 3
      ⟨14325, 14837, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_68 :
    pcp006_odBoxOk 3
      ⟨14837, 15349, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_69 :
    pcp006_odBoxOk 3
      ⟨15349, 15861, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_70 :
    pcp006_odBoxOk 3
      ⟨15861, 16373, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_71 :
    pcp006_odBoxOk 3
      ⟨16373, 16885, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_72 :
    pcp006_odBoxOk 3
      ⟨16885, 17397, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_73 :
    pcp006_odBoxOk 3
      ⟨17397, 17909, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_74 :
    pcp006_odBoxOk 3
      ⟨17909, 18421, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_75 :
    pcp006_odBoxOk 3
      ⟨18421, 18933, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_76 :
    pcp006_odBoxOk 3
      ⟨18933, 19445, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_77 :
    pcp006_odBoxOk 3
      ⟨19445, 19957, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_78 :
    pcp006_odBoxOk 3
      ⟨19957, 20469, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_79 :
    pcp006_odBoxOk 3
      ⟨20469, 20981, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_80 :
    pcp006_odBoxOk 3
      ⟨20981, 21493, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_81 :
    pcp006_odBoxOk 3
      ⟨21493, 22517, 1024, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_82 :
    pcp006_odBoxOk 3
      ⟨22517, 23541, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_83 :
    pcp006_odBoxOk 3
      ⟨23541, 24565, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_84 :
    pcp006_odBoxOk 3
      ⟨24565, 25589, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_85 :
    pcp006_odBoxOk 3
      ⟨25589, 26613, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_86 :
    pcp006_odBoxOk 3
      ⟨26613, 27637, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_87 :
    pcp006_odBoxOk 3
      ⟨27637, 28661, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_88 :
    pcp006_odBoxOk 3
      ⟨28661, 29685, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_89 :
    pcp006_odBoxOk 3
      ⟨29685, 30709, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_90 :
    pcp006_odBoxOk 3
      ⟨30709, 31733, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_91 :
    pcp006_odBoxOk 3
      ⟨31733, 32757, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_92 :
    pcp006_odBoxOk 3
      ⟨32757, 33781, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_93 :
    pcp006_odBoxOk 3
      ⟨33781, 34805, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_94 :
    pcp006_odBoxOk 3
      ⟨34805, 36853, 1024, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_95 :
    pcp006_odBoxOk 3
      ⟨36853, 38901, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_96 :
    pcp006_odBoxOk 3
      ⟨38901, 40949, 1024, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_97 :
    pcp006_odBoxOk 3
      ⟨40949, 42997, 1024, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_98 :
    pcp006_odBoxOk 3
      ⟨42997, 45045, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_99 :
    pcp006_odBoxOk 3
      ⟨45045, 47093, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od3_s2_100 :
    pcp006_odBoxOk 3
      ⟨47093, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp006_od3_s2_boxes_c0 : List OddFastBox :=
  [⟨6249, 6253, 1024, 48, 14, 1, false⟩, ⟨6253, 6261, 1024, 42, 14, 1, false⟩,
   ⟨6261, 6269, 1024, 42, 14, 1, false⟩, ⟨6269, 6277, 1024, 42, 14, 1, false⟩,
   ⟨6277, 6293, 1024, 42, 15, 1, false⟩, ⟨6293, 6309, 1024, 42, 14, 1, false⟩,
   ⟨6309, 6325, 1024, 42, 13, 1, false⟩, ⟨6325, 6341, 1024, 42, 12, 1, false⟩,
   ⟨6341, 6357, 1024, 42, 12, 1, false⟩, ⟨6357, 6373, 1024, 42, 12, 1, false⟩,
   ⟨6373, 6389, 1024, 42, 12, 1, false⟩, ⟨6389, 6421, 1024, 42, 14, 1, false⟩,
   ⟨6421, 6453, 1024, 42, 12, 1, false⟩, ⟨6453, 6485, 1024, 42, 12, 1, false⟩,
   ⟨6485, 6517, 1024, 42, 12, 1, false⟩, ⟨6517, 6549, 1024, 42, 11, 1, false⟩,
   ⟨6549, 6581, 1024, 42, 11, 1, false⟩, ⟨6581, 6613, 1024, 42, 11, 1, false⟩,
   ⟨6613, 6645, 1024, 42, 10, 1, false⟩, ⟨6645, 6677, 1024, 42, 10, 1, false⟩,
   ⟨6677, 6709, 1024, 42, 10, 1, false⟩, ⟨6709, 6773, 1024, 42, 13, 1, false⟩,
   ⟨6773, 6837, 1024, 42, 11, 1, false⟩, ⟨6837, 6901, 1024, 42, 10, 1, false⟩,
   ⟨6901, 6965, 1024, 42, 10, 1, false⟩, ⟨6965, 7029, 1024, 42, 10, 1, false⟩,
   ⟨7029, 7093, 1024, 42, 10, 1, false⟩, ⟨7093, 7157, 1024, 42, 9, 1, false⟩,
   ⟨7157, 7221, 1024, 42, 9, 1, false⟩, ⟨7221, 7285, 1024, 41, 9, 1, false⟩,
   ⟨7285, 7349, 1024, 41, 9, 1, false⟩, ⟨7349, 7413, 1024, 41, 8, 1, false⟩,
   ⟨7413, 7477, 1024, 41, 8, 1, false⟩, ⟨7477, 7541, 1024, 41, 8, 1, false⟩,
   ⟨7541, 7669, 1024, 41, 10, 1, false⟩, ⟨7669, 7797, 1024, 41, 9, 1, false⟩,
   ⟨7797, 7925, 1024, 41, 9, 1, false⟩, ⟨7925, 8053, 1024, 41, 8, 1, false⟩,
   ⟨8053, 8181, 1024, 41, 8, 1, false⟩, ⟨8181, 8309, 1024, 41, 8, 1, false⟩,
   ⟨8309, 8437, 1024, 40, 8, 1, false⟩, ⟨8437, 8565, 1024, 40, 7, 1, false⟩,
   ⟨8565, 8693, 1024, 40, 7, 1, false⟩, ⟨8693, 8821, 1024, 40, 7, 1, false⟩,
   ⟨8821, 8949, 1024, 40, 7, 1, false⟩, ⟨8949, 9077, 1024, 40, 7, 1, false⟩,
   ⟨9077, 9205, 1024, 40, 7, 1, false⟩, ⟨9205, 9333, 1024, 40, 7, 1, false⟩,
   ⟨9333, 9461, 1024, 39, 7, 1, false⟩, ⟨9461, 9717, 1024, 39, 9, 1, false⟩,
   ⟨9717, 9973, 1024, 39, 8, 1, false⟩, ⟨9973, 10229, 1024, 39, 7, 1, false⟩,
   ⟨10229, 10485, 1024, 39, 7, 1, false⟩, ⟨10485, 10741, 1024, 38, 7, 1, false⟩,
   ⟨10741, 10997, 1024, 38, 7, 1, false⟩, ⟨10997, 11253, 1024, 38, 7, 1, false⟩,
   ⟨11253, 11509, 1024, 38, 6, 1, false⟩, ⟨11509, 11765, 1024, 37, 6, 1, false⟩,
   ⟨11765, 12021, 1024, 37, 6, 1, false⟩, ⟨12021, 12277, 1024, 37, 6, 1, false⟩]
def pcp006_od3_s2_boxes_c1 : List OddFastBox :=
  [⟨12277, 12533, 1024, 37, 6, 1, false⟩, ⟨12533, 12789, 1024, 36, 5, 1, false⟩,
   ⟨12789, 13045, 1024, 36, 5, 1, false⟩, ⟨13045, 13301, 1024, 36, 5, 1, false⟩,
   ⟨13301, 13557, 1024, 36, 5, 1, false⟩, ⟨13557, 13813, 1024, 35, 5, 1, false⟩,
   ⟨13813, 14325, 1024, 35, 9, 1, false⟩, ⟨14325, 14837, 1024, 35, 7, 1, false⟩,
   ⟨14837, 15349, 1024, 34, 7, 1, false⟩, ⟨15349, 15861, 1024, 34, 6, 1, false⟩,
   ⟨15861, 16373, 1024, 33, 6, 1, false⟩, ⟨16373, 16885, 1024, 33, 6, 1, false⟩,
   ⟨16885, 17397, 1024, 32, 5, 1, false⟩, ⟨17397, 17909, 1024, 32, 5, 1, false⟩,
   ⟨17909, 18421, 1024, 31, 6, 0, false⟩, ⟨18421, 18933, 1024, 31, 6, 0, false⟩,
   ⟨18933, 19445, 1024, 30, 5, 0, false⟩, ⟨19445, 19957, 1024, 30, 5, 0, false⟩,
   ⟨19957, 20469, 1024, 29, 5, 0, false⟩, ⟨20469, 20981, 1024, 29, 5, 0, false⟩,
   ⟨20981, 21493, 1024, 28, 5, 0, false⟩, ⟨21493, 22517, 1024, 28, 8, 1, false⟩,
   ⟨22517, 23541, 1024, 27, 6, 1, false⟩, ⟨23541, 24565, 1024, 26, 6, 0, false⟩,
   ⟨24565, 25589, 1024, 25, 6, 0, false⟩, ⟨25589, 26613, 1024, 24, 5, 0, false⟩,
   ⟨26613, 27637, 1024, 23, 5, 0, false⟩, ⟨27637, 28661, 1024, 22, 5, 0, false⟩,
   ⟨28661, 29685, 1024, 21, 5, 0, false⟩, ⟨29685, 30709, 1024, 20, 5, 0, false⟩,
   ⟨30709, 31733, 1024, 19, 5, 0, false⟩, ⟨31733, 32757, 1024, 18, 4, 0, false⟩,
   ⟨32757, 33781, 1024, 17, 4, 0, false⟩, ⟨33781, 34805, 1024, 16, 4, 0, false⟩,
   ⟨34805, 36853, 1024, 15, 7, 0, false⟩, ⟨36853, 38901, 1024, 13, 6, 0, false⟩,
   ⟨38901, 40949, 1024, 11, 6, 0, false⟩, ⟨40949, 42997, 1024, 9, 6, 0, false⟩,
   ⟨42997, 45045, 1024, 7, 5, 0, false⟩, ⟨45045, 47093, 1024, 5, 4, 0, false⟩,
   ⟨47093, 49152, 1024, 3, 3, 0, false⟩]
def pcp006_od3_s2_boxes : List OddFastBox :=
  pcp006_od3_s2_boxes_c0 ++ pcp006_od3_s2_boxes_c1
private theorem pcp006_od3_s2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 3 48 1 49152 1024
      12277 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 3 48 1 49152 1024
      6249 1024 (pcp006_od3_s2_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_59 <|
  hr
private theorem pcp006_od3_s2_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 3 48 1 49152 1024
      12277 1024 pcp006_od3_s2_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od3_s2_100 <|
  checkOddSegFast_nil (by decide)
theorem pcp006_od3_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 3 48 1 49152 1024
      6249 1024 pcp006_od3_s2_boxes = true :=
  pcp006_od3_s2_ok_s0 <|
  pcp006_od3_s2_ok_last

theorem pcp006_od3_s2 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 3
        6249 1024 49152 1024) :=
  pcp006_oddSeg 3 6249 1024 (by decide) 49152 1024 (by decide)
    pcp006_od3_s2_boxes rfl pcp006_od3_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
