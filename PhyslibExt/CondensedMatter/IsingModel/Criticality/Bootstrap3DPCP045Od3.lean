/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP045Core

/-!
# Parent Odd Continuum Chunk 3 for `[103/200,517/1000]x[1383/1000,693/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp045_od3_s0_0 :
    pcp045_odBoxOk 3
      ⟨257, 258, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_1 :
    pcp045_odBoxOk 3
      ⟨129, 130, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_2 :
    pcp045_odBoxOk 3
      ⟨130, 131, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_3 :
    pcp045_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_4 :
    pcp045_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_5 :
    pcp045_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_6 :
    pcp045_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_7 :
    pcp045_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_8 :
    pcp045_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_9 :
    pcp045_odBoxOk 3
      ⟨137, 138, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_10 :
    pcp045_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_11 :
    pcp045_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_12 :
    pcp045_odBoxOk 3
      ⟨278, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_13 :
    pcp045_odBoxOk 3
      ⟨279, 280, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_14 :
    pcp045_odBoxOk 3
      ⟨280, 281, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_15 :
    pcp045_odBoxOk 3
      ⟨281, 282, 64, 44, 17, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_16 :
    pcp045_odBoxOk 3
      ⟨282, 283, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_17 :
    pcp045_odBoxOk 3
      ⟨566, 567, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_18 :
    pcp045_odBoxOk 3
      ⟨567, 568, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_19 :
    pcp045_odBoxOk 3
      ⟨1136, 1137, 256, 50, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_20 :
    pcp045_odBoxOk 3
      ⟨1137, 1138, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp045_od3_s0_21 :
    pcp045_odBoxOk 3
      ⟨4552, 4553, 1024, 50, 17, 4, true⟩ = true := by
  decide +kernel
def pcp045_od3_s0_boxes : List OddFastBox :=
  [⟨257, 258, 64, 44, 14, 1, true⟩, ⟨129, 130, 32, 44, 14, 4, true⟩,
   ⟨130, 131, 32, 44, 14, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 14, 1, true⟩,
   ⟨136, 137, 32, 44, 14, 1, true⟩, ⟨137, 138, 32, 44, 16, 1, true⟩,
   ⟨276, 277, 64, 44, 13, 1, true⟩, ⟨277, 278, 64, 44, 14, 1, true⟩,
   ⟨278, 279, 64, 44, 14, 1, true⟩, ⟨279, 280, 64, 44, 14, 1, true⟩,
   ⟨280, 281, 64, 44, 15, 1, true⟩, ⟨281, 282, 64, 44, 17, 1, true⟩,
   ⟨282, 283, 64, 44, 15, 4, true⟩, ⟨566, 567, 128, 44, 14, 4, true⟩,
   ⟨567, 568, 128, 44, 15, 4, true⟩, ⟨1136, 1137, 256, 50, 15, 4, true⟩,
   ⟨1137, 1138, 256, 50, 16, 4, true⟩, ⟨4552, 4553, 1024, 50, 17, 4, true⟩]
theorem pcp045_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 3 48 1 4553 1024 257 64 pcp045_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od3_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 3
        257 64 4553 1024) :=
  pcp045_oddSeg 3 257 64 (by decide) 4553 1024 (by decide)
    pcp045_od3_s0_boxes rfl pcp045_od3_s0_ok

theorem pcp045_od3_s1_0 :
    pcp045_odBoxOk 3
      ⟨4969, 4971, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_1 :
    pcp045_odBoxOk 3
      ⟨4971, 4975, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_2 :
    pcp045_odBoxOk 3
      ⟨4975, 4979, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_3 :
    pcp045_odBoxOk 3
      ⟨4979, 4987, 1024, 44, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_4 :
    pcp045_odBoxOk 3
      ⟨4987, 4995, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_5 :
    pcp045_odBoxOk 3
      ⟨4995, 5003, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_6 :
    pcp045_odBoxOk 3
      ⟨5003, 5011, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_7 :
    pcp045_odBoxOk 3
      ⟨5011, 5019, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_8 :
    pcp045_odBoxOk 3
      ⟨5019, 5027, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_9 :
    pcp045_odBoxOk 3
      ⟨5027, 5035, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_10 :
    pcp045_odBoxOk 3
      ⟨5035, 5043, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_11 :
    pcp045_odBoxOk 3
      ⟨5043, 5051, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_12 :
    pcp045_odBoxOk 3
      ⟨5051, 5059, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_13 :
    pcp045_odBoxOk 3
      ⟨5059, 5067, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_14 :
    pcp045_odBoxOk 3
      ⟨5067, 5075, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_15 :
    pcp045_odBoxOk 3
      ⟨5075, 5083, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_16 :
    pcp045_odBoxOk 3
      ⟨5083, 5091, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_17 :
    pcp045_odBoxOk 3
      ⟨5091, 5099, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_18 :
    pcp045_odBoxOk 3
      ⟨5099, 5107, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_19 :
    pcp045_odBoxOk 3
      ⟨5107, 5115, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_20 :
    pcp045_odBoxOk 3
      ⟨5115, 5123, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_21 :
    pcp045_odBoxOk 3
      ⟨5123, 5131, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_22 :
    pcp045_odBoxOk 3
      ⟨5131, 5139, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_23 :
    pcp045_odBoxOk 3
      ⟨5139, 5147, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_24 :
    pcp045_odBoxOk 3
      ⟨5147, 5155, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_25 :
    pcp045_odBoxOk 3
      ⟨5155, 5163, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_26 :
    pcp045_odBoxOk 3
      ⟨5163, 5171, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_27 :
    pcp045_odBoxOk 3
      ⟨5171, 5179, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_28 :
    pcp045_odBoxOk 3
      ⟨5179, 5187, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_29 :
    pcp045_odBoxOk 3
      ⟨5187, 5195, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_30 :
    pcp045_odBoxOk 3
      ⟨5195, 5203, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_31 :
    pcp045_odBoxOk 3
      ⟨5203, 5211, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_32 :
    pcp045_odBoxOk 3
      ⟨5211, 5219, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_33 :
    pcp045_odBoxOk 3
      ⟨5219, 5227, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_34 :
    pcp045_odBoxOk 3
      ⟨5227, 5235, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_35 :
    pcp045_odBoxOk 3
      ⟨5235, 5243, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_36 :
    pcp045_odBoxOk 3
      ⟨5243, 5251, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_37 :
    pcp045_odBoxOk 3
      ⟨5251, 5259, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_38 :
    pcp045_odBoxOk 3
      ⟨5259, 5267, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_39 :
    pcp045_odBoxOk 3
      ⟨5267, 5275, 1024, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_40 :
    pcp045_odBoxOk 3
      ⟨5275, 5283, 1024, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_41 :
    pcp045_odBoxOk 3
      ⟨5283, 5287, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_42 :
    pcp045_odBoxOk 3
      ⟨5287, 5291, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_43 :
    pcp045_odBoxOk 3
      ⟨5291, 5295, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_44 :
    pcp045_odBoxOk 3
      ⟨5295, 5299, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_45 :
    pcp045_odBoxOk 3
      ⟨5299, 5303, 1024, 49, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_46 :
    pcp045_odBoxOk 3
      ⟨5303, 5305, 1024, 49, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s1_47 :
    pcp045_odBoxOk 3
      ⟨5305, 5306, 1024, 49, 19, 2, false⟩ = true := by
  decide +kernel
def pcp045_od3_s1_boxes : List OddFastBox :=
  [⟨4969, 4971, 1024, 50, 17, 1, false⟩, ⟨4971, 4975, 1024, 50, 18, 1, false⟩,
   ⟨4975, 4979, 1024, 50, 16, 1, false⟩, ⟨4979, 4987, 1024, 44, 18, 2, false⟩,
   ⟨4987, 4995, 1024, 44, 16, 1, false⟩, ⟨4995, 5003, 1024, 44, 16, 1, false⟩,
   ⟨5003, 5011, 1024, 44, 15, 1, false⟩, ⟨5011, 5019, 1024, 44, 15, 1, false⟩,
   ⟨5019, 5027, 1024, 44, 15, 1, false⟩, ⟨5027, 5035, 1024, 44, 15, 1, false⟩,
   ⟨5035, 5043, 1024, 44, 14, 1, false⟩, ⟨5043, 5051, 1024, 44, 14, 1, false⟩,
   ⟨5051, 5059, 1024, 44, 14, 1, false⟩, ⟨5059, 5067, 1024, 44, 14, 1, false⟩,
   ⟨5067, 5075, 1024, 44, 14, 1, false⟩, ⟨5075, 5083, 1024, 44, 14, 1, false⟩,
   ⟨5083, 5091, 1024, 44, 14, 1, false⟩, ⟨5091, 5099, 1024, 44, 14, 1, false⟩,
   ⟨5099, 5107, 1024, 44, 14, 1, false⟩, ⟨5107, 5115, 1024, 44, 14, 1, false⟩,
   ⟨5115, 5123, 1024, 44, 14, 1, false⟩, ⟨5123, 5131, 1024, 43, 14, 1, false⟩,
   ⟨5131, 5139, 1024, 43, 14, 1, false⟩, ⟨5139, 5147, 1024, 43, 14, 1, false⟩,
   ⟨5147, 5155, 1024, 43, 14, 1, false⟩, ⟨5155, 5163, 1024, 43, 14, 1, false⟩,
   ⟨5163, 5171, 1024, 43, 14, 1, false⟩, ⟨5171, 5179, 1024, 43, 14, 1, false⟩,
   ⟨5179, 5187, 1024, 43, 14, 1, false⟩, ⟨5187, 5195, 1024, 43, 14, 1, false⟩,
   ⟨5195, 5203, 1024, 43, 14, 1, false⟩, ⟨5203, 5211, 1024, 43, 14, 1, false⟩,
   ⟨5211, 5219, 1024, 43, 14, 1, false⟩, ⟨5219, 5227, 1024, 43, 14, 1, false⟩,
   ⟨5227, 5235, 1024, 43, 14, 1, false⟩, ⟨5235, 5243, 1024, 43, 14, 1, false⟩,
   ⟨5243, 5251, 1024, 43, 15, 1, false⟩, ⟨5251, 5259, 1024, 43, 15, 1, false⟩,
   ⟨5259, 5267, 1024, 43, 15, 1, false⟩, ⟨5267, 5275, 1024, 43, 16, 1, false⟩,
   ⟨5275, 5283, 1024, 43, 16, 1, false⟩, ⟨5283, 5287, 1024, 49, 16, 1, false⟩,
   ⟨5287, 5291, 1024, 49, 16, 1, false⟩, ⟨5291, 5295, 1024, 49, 16, 1, false⟩,
   ⟨5295, 5299, 1024, 49, 17, 1, false⟩, ⟨5299, 5303, 1024, 49, 18, 2, false⟩,
   ⟨5303, 5305, 1024, 49, 18, 2, false⟩, ⟨5305, 5306, 1024, 49, 19, 2, false⟩]
theorem pcp045_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 3 48 1 5306 1024 4969 1024 pcp045_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s1_47 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od3_s1 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 3
        4969 1024 5306 1024) :=
  pcp045_oddSeg 3 4969 1024 (by decide) 5306 1024 (by decide)
    pcp045_od3_s1_boxes rfl pcp045_od3_s1_ok

theorem pcp045_od3_s2_0 :
    pcp045_odBoxOk 3
      ⟨2821, 2822, 512, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_1 :
    pcp045_odBoxOk 3
      ⟨1411, 1412, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_2 :
    pcp045_odBoxOk 3
      ⟨706, 707, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_3 :
    pcp045_odBoxOk 3
      ⟨707, 708, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_4 :
    pcp045_odBoxOk 3
      ⟨354, 355, 64, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_5 :
    pcp045_odBoxOk 3
      ⟨355, 356, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_6 :
    pcp045_odBoxOk 3
      ⟨356, 357, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_7 :
    pcp045_odBoxOk 3
      ⟨357, 358, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_8 :
    pcp045_odBoxOk 3
      ⟨358, 359, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_9 :
    pcp045_odBoxOk 3
      ⟨359, 360, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_10 :
    pcp045_odBoxOk 3
      ⟨360, 361, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_11 :
    pcp045_odBoxOk 3
      ⟨361, 362, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_12 :
    pcp045_odBoxOk 3
      ⟨181, 182, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_13 :
    pcp045_odBoxOk 3
      ⟨182, 183, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_14 :
    pcp045_odBoxOk 3
      ⟨183, 184, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_15 :
    pcp045_odBoxOk 3
      ⟨184, 185, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_16 :
    pcp045_odBoxOk 3
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_17 :
    pcp045_odBoxOk 3
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_18 :
    pcp045_odBoxOk 3
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_19 :
    pcp045_odBoxOk 3
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_20 :
    pcp045_odBoxOk 3
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_21 :
    pcp045_odBoxOk 3
      ⟨190, 191, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_22 :
    pcp045_odBoxOk 3
      ⟨191, 192, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_23 :
    pcp045_odBoxOk 3
      ⟨96, 97, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_24 :
    pcp045_odBoxOk 3
      ⟨97, 98, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_25 :
    pcp045_odBoxOk 3
      ⟨98, 99, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_26 :
    pcp045_odBoxOk 3
      ⟨99, 100, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_27 :
    pcp045_odBoxOk 3
      ⟨100, 101, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_28 :
    pcp045_odBoxOk 3
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_29 :
    pcp045_odBoxOk 3
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_30 :
    pcp045_odBoxOk 3
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_31 :
    pcp045_odBoxOk 3
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_32 :
    pcp045_odBoxOk 3
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_33 :
    pcp045_odBoxOk 3
      ⟨106, 107, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_34 :
    pcp045_odBoxOk 3
      ⟨107, 108, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_35 :
    pcp045_odBoxOk 3
      ⟨54, 55, 8, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_36 :
    pcp045_odBoxOk 3
      ⟨55, 56, 8, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_37 :
    pcp045_odBoxOk 3
      ⟨56, 57, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_38 :
    pcp045_odBoxOk 3
      ⟨57, 58, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_39 :
    pcp045_odBoxOk 3
      ⟨58, 59, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_40 :
    pcp045_odBoxOk 3
      ⟨59, 60, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_41 :
    pcp045_odBoxOk 3
      ⟨60, 61, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_42 :
    pcp045_odBoxOk 3
      ⟨61, 62, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_43 :
    pcp045_odBoxOk 3
      ⟨62, 63, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_44 :
    pcp045_odBoxOk 3
      ⟨63, 64, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_45 :
    pcp045_odBoxOk 3
      ⟨64, 65, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_46 :
    pcp045_odBoxOk 3
      ⟨65, 66, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_47 :
    pcp045_odBoxOk 3
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_48 :
    pcp045_odBoxOk 3
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_49 :
    pcp045_odBoxOk 3
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_50 :
    pcp045_odBoxOk 3
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_51 :
    pcp045_odBoxOk 3
      ⟨70, 71, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_52 :
    pcp045_odBoxOk 3
      ⟨71, 72, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_53 :
    pcp045_odBoxOk 3
      ⟨36, 37, 4, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_54 :
    pcp045_odBoxOk 3
      ⟨37, 38, 4, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_55 :
    pcp045_odBoxOk 3
      ⟨38, 39, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_56 :
    pcp045_odBoxOk 3
      ⟨39, 40, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_57 :
    pcp045_odBoxOk 3
      ⟨40, 41, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_58 :
    pcp045_odBoxOk 3
      ⟨41, 42, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_59 :
    pcp045_odBoxOk 3
      ⟨42, 43, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_60 :
    pcp045_odBoxOk 3
      ⟨43, 44, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_61 :
    pcp045_odBoxOk 3
      ⟨44, 45, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_62 :
    pcp045_odBoxOk 3
      ⟨45, 46, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_63 :
    pcp045_odBoxOk 3
      ⟨46, 47, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_64 :
    pcp045_odBoxOk 3
      ⟨47, 48, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_65 :
    pcp045_odBoxOk 3
      ⟨48, 49, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_66 :
    pcp045_odBoxOk 3
      ⟨49, 50, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_67 :
    pcp045_odBoxOk 3
      ⟨50, 51, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_68 :
    pcp045_odBoxOk 3
      ⟨51, 52, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_69 :
    pcp045_odBoxOk 3
      ⟨52, 53, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_70 :
    pcp045_odBoxOk 3
      ⟨53, 54, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_71 :
    pcp045_odBoxOk 3
      ⟨54, 55, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_72 :
    pcp045_odBoxOk 3
      ⟨55, 56, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_73 :
    pcp045_odBoxOk 3
      ⟨56, 57, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_74 :
    pcp045_odBoxOk 3
      ⟨57, 58, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_75 :
    pcp045_odBoxOk 3
      ⟨58, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_76 :
    pcp045_odBoxOk 3
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_77 :
    pcp045_odBoxOk 3
      ⟨30, 31, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_78 :
    pcp045_odBoxOk 3
      ⟨31, 32, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_79 :
    pcp045_odBoxOk 3
      ⟨32, 33, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_80 :
    pcp045_odBoxOk 3
      ⟨33, 34, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_81 :
    pcp045_odBoxOk 3
      ⟨34, 35, 2, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_82 :
    pcp045_odBoxOk 3
      ⟨35, 36, 2, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_83 :
    pcp045_odBoxOk 3
      ⟨36, 37, 2, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_84 :
    pcp045_odBoxOk 3
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_85 :
    pcp045_odBoxOk 3
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_86 :
    pcp045_odBoxOk 3
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_87 :
    pcp045_odBoxOk 3
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_88 :
    pcp045_odBoxOk 3
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_89 :
    pcp045_odBoxOk 3
      ⟨42, 43, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_90 :
    pcp045_odBoxOk 3
      ⟨43, 44, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_91 :
    pcp045_odBoxOk 3
      ⟨22, 23, 1, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_92 :
    pcp045_odBoxOk 3
      ⟨23, 24, 1, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_93 :
    pcp045_odBoxOk 3
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_94 :
    pcp045_odBoxOk 3
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_95 :
    pcp045_odBoxOk 3
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_96 :
    pcp045_odBoxOk 3
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_97 :
    pcp045_odBoxOk 3
      ⟨28, 29, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_98 :
    pcp045_odBoxOk 3
      ⟨29, 30, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_99 :
    pcp045_odBoxOk 3
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_100 :
    pcp045_odBoxOk 3
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_101 :
    pcp045_odBoxOk 3
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_102 :
    pcp045_odBoxOk 3
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_103 :
    pcp045_odBoxOk 3
      ⟨34, 36, 1, 14, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_104 :
    pcp045_odBoxOk 3
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_105 :
    pcp045_odBoxOk 3
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_106 :
    pcp045_odBoxOk 3
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_107 :
    pcp045_odBoxOk 3
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_108 :
    pcp045_odBoxOk 3
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od3_s2_109 :
    pcp045_odBoxOk 3
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od3_s2_boxes_c0 : List OddFastBox :=
  [⟨2821, 2822, 512, 49, 14, 1, false⟩, ⟨1411, 1412, 256, 49, 14, 1, false⟩,
   ⟨706, 707, 128, 43, 14, 1, false⟩, ⟨707, 708, 128, 43, 14, 1, false⟩,
   ⟨354, 355, 64, 43, 16, 1, false⟩, ⟨355, 356, 64, 43, 14, 1, false⟩,
   ⟨356, 357, 64, 43, 13, 1, false⟩, ⟨357, 358, 64, 43, 13, 1, false⟩,
   ⟨358, 359, 64, 43, 13, 1, false⟩, ⟨359, 360, 64, 43, 12, 1, false⟩,
   ⟨360, 361, 64, 43, 12, 1, false⟩, ⟨361, 362, 64, 43, 12, 1, false⟩,
   ⟨181, 182, 32, 43, 14, 1, false⟩, ⟨182, 183, 32, 43, 13, 1, false⟩,
   ⟨183, 184, 32, 43, 12, 1, false⟩, ⟨184, 185, 32, 43, 12, 1, false⟩,
   ⟨185, 186, 32, 43, 11, 1, false⟩, ⟨186, 187, 32, 43, 11, 1, false⟩,
   ⟨187, 188, 32, 43, 11, 1, false⟩, ⟨188, 189, 32, 43, 11, 1, false⟩,
   ⟨189, 190, 32, 43, 10, 1, false⟩, ⟨190, 191, 32, 43, 10, 1, false⟩,
   ⟨191, 192, 32, 43, 10, 1, false⟩, ⟨96, 97, 16, 42, 12, 1, false⟩,
   ⟨97, 98, 16, 42, 11, 1, false⟩, ⟨98, 99, 16, 42, 10, 1, false⟩,
   ⟨99, 100, 16, 42, 10, 1, false⟩, ⟨100, 101, 16, 42, 10, 1, false⟩,
   ⟨101, 102, 16, 42, 9, 1, false⟩, ⟨102, 103, 16, 42, 9, 1, false⟩,
   ⟨103, 104, 16, 42, 9, 1, false⟩, ⟨104, 105, 16, 42, 9, 1, false⟩,
   ⟨105, 106, 16, 42, 9, 1, false⟩, ⟨106, 107, 16, 42, 8, 1, false⟩,
   ⟨107, 108, 16, 42, 8, 1, false⟩, ⟨54, 55, 8, 42, 11, 1, false⟩, ⟨55, 56, 8, 42, 10, 1, false⟩,
   ⟨56, 57, 8, 41, 9, 1, false⟩, ⟨57, 58, 8, 41, 9, 1, false⟩, ⟨58, 59, 8, 41, 8, 1, false⟩,
   ⟨59, 60, 8, 41, 8, 1, false⟩, ⟨60, 61, 8, 41, 8, 1, false⟩, ⟨61, 62, 8, 41, 7, 1, false⟩,
   ⟨62, 63, 8, 41, 7, 1, false⟩, ⟨63, 64, 8, 41, 7, 1, false⟩, ⟨64, 65, 8, 40, 7, 1, false⟩,
   ⟨65, 66, 8, 40, 7, 1, false⟩, ⟨66, 67, 8, 40, 7, 1, false⟩, ⟨67, 68, 8, 40, 7, 1, false⟩,
   ⟨68, 69, 8, 40, 7, 1, false⟩, ⟨69, 70, 8, 40, 7, 1, false⟩, ⟨70, 71, 8, 40, 6, 1, false⟩,
   ⟨71, 72, 8, 40, 6, 1, false⟩, ⟨36, 37, 4, 39, 9, 1, false⟩, ⟨37, 38, 4, 39, 8, 1, false⟩,
   ⟨38, 39, 4, 39, 7, 1, false⟩, ⟨39, 40, 4, 39, 7, 1, false⟩, ⟨40, 41, 4, 38, 7, 1, false⟩,
   ⟨41, 42, 4, 38, 7, 1, false⟩, ⟨42, 43, 4, 38, 7, 1, false⟩]
def pcp045_od3_s2_boxes_c1 : List OddFastBox :=
  [⟨43, 44, 4, 38, 7, 1, false⟩, ⟨44, 45, 4, 37, 6, 1, false⟩, ⟨45, 46, 4, 37, 6, 1, false⟩,
   ⟨46, 47, 4, 37, 6, 1, false⟩, ⟨47, 48, 4, 37, 6, 1, false⟩, ⟨48, 49, 4, 36, 6, 1, false⟩,
   ⟨49, 50, 4, 36, 6, 1, false⟩, ⟨50, 51, 4, 36, 5, 1, false⟩, ⟨51, 52, 4, 36, 5, 1, false⟩,
   ⟨52, 53, 4, 35, 5, 1, false⟩, ⟨53, 54, 4, 35, 5, 1, false⟩, ⟨54, 55, 4, 35, 5, 1, false⟩,
   ⟨55, 56, 4, 35, 5, 1, false⟩, ⟨56, 57, 4, 34, 5, 1, false⟩, ⟨57, 58, 4, 34, 5, 1, false⟩,
   ⟨58, 59, 4, 34, 5, 1, false⟩, ⟨59, 60, 4, 34, 5, 1, false⟩, ⟨30, 31, 2, 33, 7, 1, false⟩,
   ⟨31, 32, 2, 33, 7, 1, false⟩, ⟨32, 33, 2, 32, 6, 1, false⟩, ⟨33, 34, 2, 32, 6, 1, false⟩,
   ⟨34, 35, 2, 31, 5, 1, false⟩, ⟨35, 36, 2, 31, 5, 1, false⟩, ⟨36, 37, 2, 30, 5, 1, false⟩,
   ⟨37, 38, 2, 30, 6, 0, false⟩, ⟨38, 39, 2, 29, 5, 0, false⟩, ⟨39, 40, 2, 29, 5, 0, false⟩,
   ⟨40, 41, 2, 28, 5, 0, false⟩, ⟨41, 42, 2, 28, 5, 0, false⟩, ⟨42, 43, 2, 27, 4, 0, false⟩,
   ⟨43, 44, 2, 27, 4, 0, false⟩, ⟨22, 23, 1, 26, 7, 1, false⟩, ⟨23, 24, 1, 25, 7, 0, false⟩,
   ⟨24, 25, 1, 24, 5, 0, false⟩, ⟨25, 26, 1, 23, 5, 0, false⟩, ⟨26, 27, 1, 22, 5, 0, false⟩,
   ⟨27, 28, 1, 21, 5, 0, false⟩, ⟨28, 29, 1, 20, 4, 0, false⟩, ⟨29, 30, 1, 19, 4, 0, false⟩,
   ⟨30, 31, 1, 18, 4, 0, false⟩, ⟨31, 32, 1, 17, 4, 0, false⟩, ⟨32, 33, 1, 16, 4, 0, false⟩,
   ⟨33, 34, 1, 15, 4, 0, false⟩, ⟨34, 36, 1, 14, 9, 0, false⟩, ⟨36, 38, 1, 12, 6, 0, false⟩,
   ⟨38, 40, 1, 10, 5, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
def pcp045_od3_s2_boxes : List OddFastBox :=
  pcp045_od3_s2_boxes_c0 ++ pcp045_od3_s2_boxes_c1
private theorem pcp045_od3_s2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 3 48 1 48 1
      43 4 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 3 48 1 48 1
      2821 512 (pcp045_od3_s2_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_59 <|
  hr
private theorem pcp045_od3_s2_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 3 48 1 48 1
      43 4 pcp045_od3_s2_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od3_s2_109 <|
  checkOddSegFast_nil (by decide)
theorem pcp045_od3_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 3 48 1 48 1
      2821 512 pcp045_od3_s2_boxes = true :=
  pcp045_od3_s2_ok_s0 <|
  pcp045_od3_s2_ok_last

theorem pcp045_od3_s2 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 3
        2821 512 48 1) :=
  pcp045_oddSeg 3 2821 512 (by decide) 48 1 (by decide)
    pcp045_od3_s2_boxes rfl pcp045_od3_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
