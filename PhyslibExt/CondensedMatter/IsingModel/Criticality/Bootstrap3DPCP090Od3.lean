/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP090Core

/-!
# Parent Odd Continuum Chunk 3 for `[103/200,517/1000]x[1103/800,2211/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp090_od3_s0_0 :
    pcp090_odBoxOk 3
      ⟨257, 258, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od3_s0_1 :
    pcp090_odBoxOk 3
      ⟨129, 130, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp090_od3_s0_2 :
    pcp090_odBoxOk 3
      ⟨130, 131, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od3_s0_3 :
    pcp090_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od3_s0_4 :
    pcp090_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od3_s0_5 :
    pcp090_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od3_s0_6 :
    pcp090_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od3_s0_7 :
    pcp090_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od3_s0_8 :
    pcp090_odBoxOk 3
      ⟨136, 137, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od3_s0_9 :
    pcp090_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od3_s0_10 :
    pcp090_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od3_s0_11 :
    pcp090_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od3_s0_12 :
    pcp090_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od3_s0_13 :
    pcp090_odBoxOk 3
      ⟨278, 279, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od3_s0_14 :
    pcp090_odBoxOk 3
      ⟨279, 280, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp090_od3_s0_15 :
    pcp090_odBoxOk 3
      ⟨560, 561, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od3_s0_16 :
    pcp090_odBoxOk 3
      ⟨561, 562, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp090_od3_s0_17 :
    pcp090_odBoxOk 3
      ⟨562, 563, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp090_od3_s0_18 :
    pcp090_odBoxOk 3
      ⟨1126, 1127, 256, 50, 17, 4, true⟩ = true := by
  decide +kernel
def pcp090_od3_s0_boxes : List OddFastBox :=
  [⟨257, 258, 64, 44, 15, 1, true⟩, ⟨129, 130, 32, 44, 14, 4, true⟩,
   ⟨130, 131, 32, 44, 14, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 14, 1, true⟩, ⟨135, 136, 32, 44, 14, 1, true⟩,
   ⟨136, 137, 32, 44, 15, 1, true⟩, ⟨274, 275, 64, 44, 13, 1, true⟩,
   ⟨275, 276, 64, 44, 13, 1, true⟩, ⟨276, 277, 64, 44, 14, 1, true⟩,
   ⟨277, 278, 64, 44, 14, 1, true⟩, ⟨278, 279, 64, 44, 15, 1, true⟩,
   ⟨279, 280, 64, 44, 14, 4, true⟩, ⟨560, 561, 128, 44, 16, 1, true⟩,
   ⟨561, 562, 128, 44, 14, 4, true⟩, ⟨562, 563, 128, 44, 16, 4, true⟩,
   ⟨1126, 1127, 256, 50, 17, 4, true⟩]
theorem pcp090_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 3 48 1 1127 256 257 64 pcp090_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp090_od3_s0 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 3
        257 64 1127 256) :=
  pcp090_oddSeg 3 257 64 (by decide) 1127 256 (by decide)
    pcp090_od3_s0_boxes rfl pcp090_od3_s0_ok

theorem pcp090_od3_s1_0 :
    pcp090_odBoxOk 3
      ⟨5100, 5101, 1024, 50, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_1 :
    pcp090_odBoxOk 3
      ⟨5101, 5103, 1024, 50, 19, 2, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_2 :
    pcp090_odBoxOk 3
      ⟨5103, 5105, 1024, 50, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_3 :
    pcp090_odBoxOk 3
      ⟨5105, 5107, 1024, 50, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_4 :
    pcp090_odBoxOk 3
      ⟨5107, 5111, 1024, 50, 19, 2, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_5 :
    pcp090_odBoxOk 3
      ⟨5111, 5115, 1024, 50, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_6 :
    pcp090_odBoxOk 3
      ⟨5115, 5119, 1024, 50, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_7 :
    pcp090_odBoxOk 3
      ⟨5119, 5123, 1024, 50, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_8 :
    pcp090_odBoxOk 3
      ⟨5123, 5127, 1024, 49, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_9 :
    pcp090_odBoxOk 3
      ⟨5127, 5131, 1024, 49, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_10 :
    pcp090_odBoxOk 3
      ⟨5131, 5135, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_11 :
    pcp090_odBoxOk 3
      ⟨5135, 5139, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_12 :
    pcp090_odBoxOk 3
      ⟨5139, 5143, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_13 :
    pcp090_odBoxOk 3
      ⟨5143, 5147, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_14 :
    pcp090_odBoxOk 3
      ⟨5147, 5151, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_15 :
    pcp090_odBoxOk 3
      ⟨5151, 5155, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_16 :
    pcp090_odBoxOk 3
      ⟨5155, 5159, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_17 :
    pcp090_odBoxOk 3
      ⟨5159, 5163, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_18 :
    pcp090_odBoxOk 3
      ⟨5163, 5167, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_19 :
    pcp090_odBoxOk 3
      ⟨5167, 5171, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_20 :
    pcp090_odBoxOk 3
      ⟨5171, 5175, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_21 :
    pcp090_odBoxOk 3
      ⟨5175, 5179, 1024, 49, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_22 :
    pcp090_odBoxOk 3
      ⟨5179, 5183, 1024, 49, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_23 :
    pcp090_odBoxOk 3
      ⟨5183, 5187, 1024, 49, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_24 :
    pcp090_odBoxOk 3
      ⟨5187, 5191, 1024, 49, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_25 :
    pcp090_odBoxOk 3
      ⟨5191, 5193, 1024, 49, 20, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_26 :
    pcp090_odBoxOk 3
      ⟨5193, 5195, 1024, 49, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_27 :
    pcp090_odBoxOk 3
      ⟨5195, 5197, 1024, 49, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_28 :
    pcp090_odBoxOk 3
      ⟨5197, 5199, 1024, 49, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_29 :
    pcp090_odBoxOk 3
      ⟨5199, 5200, 1024, 49, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_30 :
    pcp090_odBoxOk 3
      ⟨5200, 5201, 1024, 49, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s1_31 :
    pcp090_odBoxOk 3
      ⟨5201, 5202, 1024, 49, 19, 2, false⟩ = true := by
  decide +kernel
def pcp090_od3_s1_boxes : List OddFastBox :=
  [⟨5100, 5101, 1024, 50, 18, 2, false⟩, ⟨5101, 5103, 1024, 50, 19, 2, false⟩,
   ⟨5103, 5105, 1024, 50, 18, 2, false⟩, ⟨5105, 5107, 1024, 50, 17, 2, false⟩,
   ⟨5107, 5111, 1024, 50, 19, 2, false⟩, ⟨5111, 5115, 1024, 50, 18, 2, false⟩,
   ⟨5115, 5119, 1024, 50, 17, 2, false⟩, ⟨5119, 5123, 1024, 50, 17, 2, false⟩,
   ⟨5123, 5127, 1024, 49, 18, 1, false⟩, ⟨5127, 5131, 1024, 49, 18, 1, false⟩,
   ⟨5131, 5135, 1024, 49, 17, 1, false⟩, ⟨5135, 5139, 1024, 49, 17, 1, false⟩,
   ⟨5139, 5143, 1024, 49, 17, 1, false⟩, ⟨5143, 5147, 1024, 49, 17, 1, false⟩,
   ⟨5147, 5151, 1024, 49, 17, 1, false⟩, ⟨5151, 5155, 1024, 49, 17, 1, false⟩,
   ⟨5155, 5159, 1024, 49, 17, 1, false⟩, ⟨5159, 5163, 1024, 49, 17, 1, false⟩,
   ⟨5163, 5167, 1024, 49, 17, 1, false⟩, ⟨5167, 5171, 1024, 49, 17, 1, false⟩,
   ⟨5171, 5175, 1024, 49, 17, 1, false⟩, ⟨5175, 5179, 1024, 49, 18, 1, false⟩,
   ⟨5179, 5183, 1024, 49, 17, 2, false⟩, ⟨5183, 5187, 1024, 49, 17, 2, false⟩,
   ⟨5187, 5191, 1024, 49, 18, 2, false⟩, ⟨5191, 5193, 1024, 49, 20, 1, false⟩,
   ⟨5193, 5195, 1024, 49, 17, 2, false⟩, ⟨5195, 5197, 1024, 49, 18, 2, false⟩,
   ⟨5197, 5199, 1024, 49, 18, 2, false⟩, ⟨5199, 5200, 1024, 49, 18, 2, false⟩,
   ⟨5200, 5201, 1024, 49, 18, 2, false⟩, ⟨5201, 5202, 1024, 49, 19, 2, false⟩]
theorem pcp090_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 3 48 1 5202 1024 5100 1024 pcp090_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s1_31 <|
  checkOddSegFast_nil (by decide)

theorem pcp090_od3_s1 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 3
        5100 1024 5202 1024) :=
  pcp090_oddSeg 3 5100 1024 (by decide) 5202 1024 (by decide)
    pcp090_od3_s1_boxes rfl pcp090_od3_s1_ok

theorem pcp090_od3_s2_0 :
    pcp090_odBoxOk 3
      ⟨2785, 2786, 512, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_1 :
    pcp090_odBoxOk 3
      ⟨1393, 1394, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_2 :
    pcp090_odBoxOk 3
      ⟨697, 698, 128, 43, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_3 :
    pcp090_odBoxOk 3
      ⟨698, 699, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_4 :
    pcp090_odBoxOk 3
      ⟨699, 700, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_5 :
    pcp090_odBoxOk 3
      ⟨700, 701, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_6 :
    pcp090_odBoxOk 3
      ⟨701, 703, 128, 43, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_7 :
    pcp090_odBoxOk 3
      ⟨703, 705, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_8 :
    pcp090_odBoxOk 3
      ⟨705, 707, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_9 :
    pcp090_odBoxOk 3
      ⟨707, 709, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_10 :
    pcp090_odBoxOk 3
      ⟨709, 711, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_11 :
    pcp090_odBoxOk 3
      ⟨711, 713, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_12 :
    pcp090_odBoxOk 3
      ⟨713, 715, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_13 :
    pcp090_odBoxOk 3
      ⟨715, 717, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_14 :
    pcp090_odBoxOk 3
      ⟨717, 719, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_15 :
    pcp090_odBoxOk 3
      ⟨719, 723, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_16 :
    pcp090_odBoxOk 3
      ⟨723, 727, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_17 :
    pcp090_odBoxOk 3
      ⟨727, 731, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_18 :
    pcp090_odBoxOk 3
      ⟨731, 735, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_19 :
    pcp090_odBoxOk 3
      ⟨735, 739, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_20 :
    pcp090_odBoxOk 3
      ⟨739, 743, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_21 :
    pcp090_odBoxOk 3
      ⟨743, 747, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_22 :
    pcp090_odBoxOk 3
      ⟨747, 751, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_23 :
    pcp090_odBoxOk 3
      ⟨751, 755, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_24 :
    pcp090_odBoxOk 3
      ⟨755, 759, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_25 :
    pcp090_odBoxOk 3
      ⟨759, 763, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_26 :
    pcp090_odBoxOk 3
      ⟨763, 771, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_27 :
    pcp090_odBoxOk 3
      ⟨771, 779, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_28 :
    pcp090_odBoxOk 3
      ⟨779, 787, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_29 :
    pcp090_odBoxOk 3
      ⟨787, 795, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_30 :
    pcp090_odBoxOk 3
      ⟨795, 803, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_31 :
    pcp090_odBoxOk 3
      ⟨803, 811, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_32 :
    pcp090_odBoxOk 3
      ⟨811, 819, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_33 :
    pcp090_odBoxOk 3
      ⟨819, 827, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_34 :
    pcp090_odBoxOk 3
      ⟨827, 835, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_35 :
    pcp090_odBoxOk 3
      ⟨835, 843, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_36 :
    pcp090_odBoxOk 3
      ⟨843, 851, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_37 :
    pcp090_odBoxOk 3
      ⟨851, 859, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_38 :
    pcp090_odBoxOk 3
      ⟨859, 867, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_39 :
    pcp090_odBoxOk 3
      ⟨867, 883, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_40 :
    pcp090_odBoxOk 3
      ⟨883, 899, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_41 :
    pcp090_odBoxOk 3
      ⟨899, 915, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_42 :
    pcp090_odBoxOk 3
      ⟨915, 931, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_43 :
    pcp090_odBoxOk 3
      ⟨931, 947, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_44 :
    pcp090_odBoxOk 3
      ⟨947, 963, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_45 :
    pcp090_odBoxOk 3
      ⟨963, 979, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_46 :
    pcp090_odBoxOk 3
      ⟨979, 995, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_47 :
    pcp090_odBoxOk 3
      ⟨995, 1011, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_48 :
    pcp090_odBoxOk 3
      ⟨1011, 1027, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_49 :
    pcp090_odBoxOk 3
      ⟨1027, 1043, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_50 :
    pcp090_odBoxOk 3
      ⟨1043, 1059, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_51 :
    pcp090_odBoxOk 3
      ⟨1059, 1075, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_52 :
    pcp090_odBoxOk 3
      ⟨1075, 1091, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_53 :
    pcp090_odBoxOk 3
      ⟨1091, 1107, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_54 :
    pcp090_odBoxOk 3
      ⟨1107, 1123, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_55 :
    pcp090_odBoxOk 3
      ⟨1123, 1139, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_56 :
    pcp090_odBoxOk 3
      ⟨1139, 1155, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_57 :
    pcp090_odBoxOk 3
      ⟨1155, 1171, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_58 :
    pcp090_odBoxOk 3
      ⟨1171, 1203, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_59 :
    pcp090_odBoxOk 3
      ⟨1203, 1235, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_60 :
    pcp090_odBoxOk 3
      ⟨1235, 1267, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_61 :
    pcp090_odBoxOk 3
      ⟨1267, 1299, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_62 :
    pcp090_odBoxOk 3
      ⟨1299, 1331, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_63 :
    pcp090_odBoxOk 3
      ⟨1331, 1363, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_64 :
    pcp090_odBoxOk 3
      ⟨1363, 1395, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_65 :
    pcp090_odBoxOk 3
      ⟨1395, 1427, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_66 :
    pcp090_odBoxOk 3
      ⟨1427, 1459, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_67 :
    pcp090_odBoxOk 3
      ⟨1459, 1491, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_68 :
    pcp090_odBoxOk 3
      ⟨1491, 1523, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_69 :
    pcp090_odBoxOk 3
      ⟨1523, 1555, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_70 :
    pcp090_odBoxOk 3
      ⟨1555, 1587, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_71 :
    pcp090_odBoxOk 3
      ⟨1587, 1619, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_72 :
    pcp090_odBoxOk 3
      ⟨1619, 1651, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_73 :
    pcp090_odBoxOk 3
      ⟨1651, 1683, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_74 :
    pcp090_odBoxOk 3
      ⟨1683, 1715, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_75 :
    pcp090_odBoxOk 3
      ⟨1715, 1747, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_76 :
    pcp090_odBoxOk 3
      ⟨1747, 1779, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_77 :
    pcp090_odBoxOk 3
      ⟨1779, 1811, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_78 :
    pcp090_odBoxOk 3
      ⟨1811, 1843, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_79 :
    pcp090_odBoxOk 3
      ⟨1843, 1875, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_80 :
    pcp090_odBoxOk 3
      ⟨1875, 1907, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_81 :
    pcp090_odBoxOk 3
      ⟨1907, 1939, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_82 :
    pcp090_odBoxOk 3
      ⟨1939, 1971, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_83 :
    pcp090_odBoxOk 3
      ⟨1971, 2003, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_84 :
    pcp090_odBoxOk 3
      ⟨2003, 2067, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_85 :
    pcp090_odBoxOk 3
      ⟨2067, 2131, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_86 :
    pcp090_odBoxOk 3
      ⟨2131, 2195, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_87 :
    pcp090_odBoxOk 3
      ⟨2195, 2259, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_88 :
    pcp090_odBoxOk 3
      ⟨2259, 2323, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_89 :
    pcp090_odBoxOk 3
      ⟨2323, 2387, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_90 :
    pcp090_odBoxOk 3
      ⟨2387, 2451, 128, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_91 :
    pcp090_odBoxOk 3
      ⟨2451, 2515, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_92 :
    pcp090_odBoxOk 3
      ⟨2515, 2579, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_93 :
    pcp090_odBoxOk 3
      ⟨2579, 2643, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_94 :
    pcp090_odBoxOk 3
      ⟨2643, 2707, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_95 :
    pcp090_odBoxOk 3
      ⟨2707, 2771, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_96 :
    pcp090_odBoxOk 3
      ⟨2771, 2835, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_97 :
    pcp090_odBoxOk 3
      ⟨2835, 2899, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_98 :
    pcp090_odBoxOk 3
      ⟨2899, 3027, 128, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_99 :
    pcp090_odBoxOk 3
      ⟨3027, 3155, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_100 :
    pcp090_odBoxOk 3
      ⟨3155, 3283, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_101 :
    pcp090_odBoxOk 3
      ⟨3283, 3411, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_102 :
    pcp090_odBoxOk 3
      ⟨3411, 3539, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_103 :
    pcp090_odBoxOk 3
      ⟨3539, 3667, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_104 :
    pcp090_odBoxOk 3
      ⟨3667, 3795, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_105 :
    pcp090_odBoxOk 3
      ⟨3795, 3923, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_106 :
    pcp090_odBoxOk 3
      ⟨3923, 4051, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_107 :
    pcp090_odBoxOk 3
      ⟨4051, 4179, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_108 :
    pcp090_odBoxOk 3
      ⟨4179, 4307, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_109 :
    pcp090_odBoxOk 3
      ⟨4307, 4435, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_110 :
    pcp090_odBoxOk 3
      ⟨4435, 4563, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_111 :
    pcp090_odBoxOk 3
      ⟨4563, 4819, 128, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_112 :
    pcp090_odBoxOk 3
      ⟨4819, 5075, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_113 :
    pcp090_odBoxOk 3
      ⟨5075, 5331, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_114 :
    pcp090_odBoxOk 3
      ⟨5331, 5587, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_115 :
    pcp090_odBoxOk 3
      ⟨5587, 5843, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od3_s2_116 :
    pcp090_odBoxOk 3
      ⟨5843, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp090_od3_s2_boxes_c0 : List OddFastBox :=
  [⟨2785, 2786, 512, 49, 16, 1, false⟩, ⟨1393, 1394, 256, 49, 16, 1, false⟩,
   ⟨697, 698, 128, 43, 17, 1, false⟩, ⟨698, 699, 128, 43, 15, 1, false⟩,
   ⟨699, 700, 128, 43, 14, 1, false⟩, ⟨700, 701, 128, 43, 14, 1, false⟩,
   ⟨701, 703, 128, 43, 16, 2, false⟩, ⟨703, 705, 128, 43, 14, 1, false⟩,
   ⟨705, 707, 128, 43, 14, 1, false⟩, ⟨707, 709, 128, 43, 13, 1, false⟩,
   ⟨709, 711, 128, 43, 13, 1, false⟩, ⟨711, 713, 128, 43, 12, 1, false⟩,
   ⟨713, 715, 128, 43, 12, 1, false⟩, ⟨715, 717, 128, 43, 12, 1, false⟩,
   ⟨717, 719, 128, 43, 12, 1, false⟩, ⟨719, 723, 128, 43, 14, 1, false⟩,
   ⟨723, 727, 128, 43, 13, 1, false⟩, ⟨727, 731, 128, 43, 12, 1, false⟩,
   ⟨731, 735, 128, 43, 12, 1, false⟩, ⟨735, 739, 128, 43, 11, 1, false⟩,
   ⟨739, 743, 128, 43, 11, 1, false⟩, ⟨743, 747, 128, 43, 11, 1, false⟩,
   ⟨747, 751, 128, 43, 11, 1, false⟩, ⟨751, 755, 128, 43, 10, 1, false⟩,
   ⟨755, 759, 128, 43, 10, 1, false⟩, ⟨759, 763, 128, 43, 10, 1, false⟩,
   ⟨763, 771, 128, 43, 13, 1, false⟩, ⟨771, 779, 128, 42, 11, 1, false⟩,
   ⟨779, 787, 128, 42, 10, 1, false⟩, ⟨787, 795, 128, 42, 10, 1, false⟩,
   ⟨795, 803, 128, 42, 10, 1, false⟩, ⟨803, 811, 128, 42, 9, 1, false⟩,
   ⟨811, 819, 128, 42, 9, 1, false⟩, ⟨819, 827, 128, 42, 9, 1, false⟩,
   ⟨827, 835, 128, 42, 9, 1, false⟩, ⟨835, 843, 128, 42, 9, 1, false⟩,
   ⟨843, 851, 128, 42, 8, 1, false⟩, ⟨851, 859, 128, 42, 8, 1, false⟩,
   ⟨859, 867, 128, 42, 8, 1, false⟩, ⟨867, 883, 128, 42, 11, 1, false⟩,
   ⟨883, 899, 128, 42, 9, 1, false⟩, ⟨899, 915, 128, 41, 9, 1, false⟩,
   ⟨915, 931, 128, 41, 8, 1, false⟩, ⟨931, 947, 128, 41, 8, 1, false⟩,
   ⟨947, 963, 128, 41, 8, 1, false⟩, ⟨963, 979, 128, 41, 7, 1, false⟩,
   ⟨979, 995, 128, 41, 7, 1, false⟩, ⟨995, 1011, 128, 41, 7, 1, false⟩,
   ⟨1011, 1027, 128, 41, 7, 1, false⟩, ⟨1027, 1043, 128, 40, 7, 1, false⟩,
   ⟨1043, 1059, 128, 40, 7, 1, false⟩, ⟨1059, 1075, 128, 40, 7, 1, false⟩,
   ⟨1075, 1091, 128, 40, 7, 1, false⟩, ⟨1091, 1107, 128, 40, 7, 1, false⟩,
   ⟨1107, 1123, 128, 40, 6, 1, false⟩, ⟨1123, 1139, 128, 40, 6, 1, false⟩,
   ⟨1139, 1155, 128, 40, 6, 1, false⟩, ⟨1155, 1171, 128, 39, 6, 1, false⟩,
   ⟨1171, 1203, 128, 39, 10, 1, false⟩, ⟨1203, 1235, 128, 39, 8, 1, false⟩]
def pcp090_od3_s2_boxes_c1 : List OddFastBox :=
  [⟨1235, 1267, 128, 39, 8, 1, false⟩, ⟨1267, 1299, 128, 39, 7, 1, false⟩,
   ⟨1299, 1331, 128, 38, 7, 1, false⟩, ⟨1331, 1363, 128, 38, 7, 1, false⟩,
   ⟨1363, 1395, 128, 38, 7, 1, false⟩, ⟨1395, 1427, 128, 38, 7, 1, false⟩,
   ⟨1427, 1459, 128, 37, 7, 1, false⟩, ⟨1459, 1491, 128, 37, 6, 1, false⟩,
   ⟨1491, 1523, 128, 37, 6, 1, false⟩, ⟨1523, 1555, 128, 37, 6, 1, false⟩,
   ⟨1555, 1587, 128, 36, 6, 1, false⟩, ⟨1587, 1619, 128, 36, 6, 1, false⟩,
   ⟨1619, 1651, 128, 36, 5, 1, false⟩, ⟨1651, 1683, 128, 36, 5, 1, false⟩,
   ⟨1683, 1715, 128, 35, 5, 1, false⟩, ⟨1715, 1747, 128, 35, 5, 1, false⟩,
   ⟨1747, 1779, 128, 35, 5, 1, false⟩, ⟨1779, 1811, 128, 35, 5, 1, false⟩,
   ⟨1811, 1843, 128, 34, 5, 1, false⟩, ⟨1843, 1875, 128, 34, 5, 1, false⟩,
   ⟨1875, 1907, 128, 34, 5, 1, false⟩, ⟨1907, 1939, 128, 34, 5, 1, false⟩,
   ⟨1939, 1971, 128, 33, 5, 1, false⟩, ⟨1971, 2003, 128, 33, 5, 1, false⟩,
   ⟨2003, 2067, 128, 33, 7, 1, false⟩, ⟨2067, 2131, 128, 32, 6, 1, false⟩,
   ⟨2131, 2195, 128, 32, 6, 1, false⟩, ⟨2195, 2259, 128, 31, 5, 1, false⟩,
   ⟨2259, 2323, 128, 31, 5, 1, false⟩, ⟨2323, 2387, 128, 30, 5, 1, false⟩,
   ⟨2387, 2451, 128, 30, 7, 0, false⟩, ⟨2451, 2515, 128, 29, 5, 0, false⟩,
   ⟨2515, 2579, 128, 29, 5, 0, false⟩, ⟨2579, 2643, 128, 28, 5, 0, false⟩,
   ⟨2643, 2707, 128, 28, 5, 0, false⟩, ⟨2707, 2771, 128, 27, 5, 0, false⟩,
   ⟨2771, 2835, 128, 27, 4, 0, false⟩, ⟨2835, 2899, 128, 26, 4, 0, false⟩,
   ⟨2899, 3027, 128, 26, 7, 1, false⟩, ⟨3027, 3155, 128, 25, 7, 0, false⟩,
   ⟨3155, 3283, 128, 24, 5, 0, false⟩, ⟨3283, 3411, 128, 23, 5, 0, false⟩,
   ⟨3411, 3539, 128, 22, 5, 0, false⟩, ⟨3539, 3667, 128, 21, 5, 0, false⟩,
   ⟨3667, 3795, 128, 20, 5, 0, false⟩, ⟨3795, 3923, 128, 19, 4, 0, false⟩,
   ⟨3923, 4051, 128, 18, 4, 0, false⟩, ⟨4051, 4179, 128, 17, 4, 0, false⟩,
   ⟨4179, 4307, 128, 16, 4, 0, false⟩, ⟨4307, 4435, 128, 15, 4, 0, false⟩,
   ⟨4435, 4563, 128, 14, 4, 0, false⟩, ⟨4563, 4819, 128, 13, 7, 0, false⟩,
   ⟨4819, 5075, 128, 11, 5, 0, false⟩, ⟨5075, 5331, 128, 9, 5, 0, false⟩,
   ⟨5331, 5587, 128, 7, 5, 0, false⟩, ⟨5587, 5843, 128, 5, 4, 0, false⟩,
   ⟨5843, 6144, 128, 3, 3, 0, false⟩]
def pcp090_od3_s2_boxes : List OddFastBox :=
  pcp090_od3_s2_boxes_c0 ++ pcp090_od3_s2_boxes_c1
private theorem pcp090_od3_s2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 3 48 1 6144 128
      1235 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 3 48 1 6144 128
      2785 512 (pcp090_od3_s2_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_59 <|
  hr
private theorem pcp090_od3_s2_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 3 48 1 6144 128
      1235 128 pcp090_od3_s2_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od3_s2_116 <|
  checkOddSegFast_nil (by decide)
theorem pcp090_od3_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 3 48 1 6144 128
      2785 512 pcp090_od3_s2_boxes = true :=
  pcp090_od3_s2_ok_s0 <|
  pcp090_od3_s2_ok_last

theorem pcp090_od3_s2 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 3
        2785 512 6144 128) :=
  pcp090_oddSeg 3 2785 512 (by decide) 6144 128 (by decide)
    pcp090_od3_s2_boxes rfl pcp090_od3_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
