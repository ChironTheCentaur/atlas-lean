/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP123Core

/-!
# Parent Odd Continuum Chunk 14 for `[103/200,129/250]x[2201/1600,4407/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp123_od20_s0_0 :
    pcp123_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_1 :
    pcp123_odBoxOk 20
      ⟨85, 86, 4, 27, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_2 :
    pcp123_odBoxOk 20
      ⟨86, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_3 :
    pcp123_odBoxOk 20
      ⟨87, 89, 4, 27, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_4 :
    pcp123_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_5 :
    pcp123_odBoxOk 20
      ⟨91, 93, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_6 :
    pcp123_odBoxOk 20
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_7 :
    pcp123_odBoxOk 20
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_8 :
    pcp123_odBoxOk 20
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_9 :
    pcp123_odBoxOk 20
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_10 :
    pcp123_odBoxOk 20
      ⟨101, 105, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_11 :
    pcp123_odBoxOk 20
      ⟨105, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_12 :
    pcp123_odBoxOk 20
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_13 :
    pcp123_odBoxOk 20
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_14 :
    pcp123_odBoxOk 20
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_15 :
    pcp123_odBoxOk 20
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_16 :
    pcp123_odBoxOk 20
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_17 :
    pcp123_odBoxOk 20
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_18 :
    pcp123_odBoxOk 20
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_19 :
    pcp123_odBoxOk 20
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_20 :
    pcp123_odBoxOk 20
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_21 :
    pcp123_odBoxOk 20
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_22 :
    pcp123_odBoxOk 20
      ⟨149, 153, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_23 :
    pcp123_odBoxOk 20
      ⟨153, 161, 4, 10, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_24 :
    pcp123_odBoxOk 20
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_25 :
    pcp123_odBoxOk 20
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_26 :
    pcp123_odBoxOk 20
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od20_s0_27 :
    pcp123_odBoxOk 20
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od20_s0_boxes : List OddFastBox :=
  [⟨84, 85, 4, 27, 7, 1, true⟩, ⟨85, 86, 4, 27, 6, 1, true⟩, ⟨86, 87, 4, 27, 6, 1, false⟩,
   ⟨87, 89, 4, 27, 9, 1, false⟩, ⟨89, 91, 4, 26, 6, 1, false⟩, ⟨91, 93, 4, 26, 8, 0, false⟩,
   ⟨93, 95, 4, 25, 6, 0, false⟩, ⟨95, 97, 4, 25, 6, 0, false⟩, ⟨97, 99, 4, 24, 5, 0, false⟩,
   ⟨99, 101, 4, 24, 5, 0, false⟩, ⟨101, 105, 4, 23, 7, 1, false⟩, ⟨105, 109, 4, 22, 7, 0, false⟩,
   ⟨109, 113, 4, 21, 6, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩, ⟨117, 121, 4, 19, 5, 0, false⟩,
   ⟨121, 125, 4, 18, 5, 0, false⟩, ⟨125, 129, 4, 17, 5, 0, false⟩, ⟨129, 133, 4, 16, 5, 0, false⟩,
   ⟨133, 137, 4, 15, 5, 0, false⟩, ⟨137, 141, 4, 14, 5, 0, false⟩, ⟨141, 145, 4, 13, 5, 0, false⟩,
   ⟨145, 149, 4, 12, 4, 0, false⟩, ⟨149, 153, 4, 11, 4, 0, false⟩, ⟨153, 161, 4, 10, 8, 1, false⟩,
   ⟨161, 169, 4, 8, 6, 0, false⟩, ⟨169, 177, 4, 6, 5, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩,
   ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp123_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 20 48 1 384 8 84 4 pcp123_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od20_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od20_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 20
        84 4 384 8) :=
  pcp123_oddSeg 20 84 4 (by decide) 384 8 (by decide)
    pcp123_od20_s0_boxes rfl pcp123_od20_s0_ok

theorem pcp123_od21_s0_0 :
    pcp123_odBoxOk 21
      ⟨88, 89, 4, 26, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_1 :
    pcp123_odBoxOk 21
      ⟨89, 90, 4, 26, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_2 :
    pcp123_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_3 :
    pcp123_odBoxOk 21
      ⟨91, 92, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_4 :
    pcp123_odBoxOk 21
      ⟨46, 47, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_5 :
    pcp123_odBoxOk 21
      ⟨47, 48, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_6 :
    pcp123_odBoxOk 21
      ⟨48, 49, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_7 :
    pcp123_odBoxOk 21
      ⟨49, 50, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_8 :
    pcp123_odBoxOk 21
      ⟨50, 51, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_9 :
    pcp123_odBoxOk 21
      ⟨51, 52, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_10 :
    pcp123_odBoxOk 21
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_11 :
    pcp123_odBoxOk 21
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_12 :
    pcp123_odBoxOk 21
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_13 :
    pcp123_odBoxOk 21
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_14 :
    pcp123_odBoxOk 21
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_15 :
    pcp123_odBoxOk 21
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_16 :
    pcp123_odBoxOk 21
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_17 :
    pcp123_odBoxOk 21
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_18 :
    pcp123_odBoxOk 21
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_19 :
    pcp123_odBoxOk 21
      ⟨61, 63, 2, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_20 :
    pcp123_odBoxOk 21
      ⟨63, 65, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_21 :
    pcp123_odBoxOk 21
      ⟨65, 67, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_22 :
    pcp123_odBoxOk 21
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_23 :
    pcp123_odBoxOk 21
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_24 :
    pcp123_odBoxOk 21
      ⟨71, 73, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_25 :
    pcp123_odBoxOk 21
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_26 :
    pcp123_odBoxOk 21
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_27 :
    pcp123_odBoxOk 21
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_28 :
    pcp123_odBoxOk 21
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_29 :
    pcp123_odBoxOk 21
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_30 :
    pcp123_odBoxOk 21
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_31 :
    pcp123_odBoxOk 21
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_32 :
    pcp123_odBoxOk 21
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_33 :
    pcp123_odBoxOk 21
      ⟨89, 93, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od21_s0_34 :
    pcp123_odBoxOk 21
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od21_s0_boxes : List OddFastBox :=
  [⟨88, 89, 4, 26, 6, 1, true⟩, ⟨89, 90, 4, 26, 6, 1, true⟩, ⟨90, 91, 4, 26, 6, 1, false⟩,
   ⟨91, 92, 4, 26, 6, 1, false⟩, ⟨46, 47, 2, 25, 8, 1, false⟩, ⟨47, 48, 2, 25, 7, 1, false⟩,
   ⟨48, 49, 2, 24, 6, 1, false⟩, ⟨49, 50, 2, 24, 6, 1, false⟩, ⟨50, 51, 2, 23, 6, 1, false⟩,
   ⟨51, 52, 2, 23, 7, 0, false⟩, ⟨52, 53, 2, 22, 6, 0, false⟩, ⟨53, 54, 2, 22, 6, 0, false⟩,
   ⟨54, 55, 2, 21, 6, 0, false⟩, ⟨55, 56, 2, 21, 6, 0, false⟩, ⟨56, 57, 2, 20, 6, 0, false⟩,
   ⟨57, 58, 2, 20, 5, 0, false⟩, ⟨58, 59, 2, 19, 5, 0, false⟩, ⟨59, 60, 2, 19, 5, 0, false⟩,
   ⟨60, 61, 2, 18, 5, 0, false⟩, ⟨61, 63, 2, 18, 7, 1, false⟩, ⟨63, 65, 2, 17, 7, 1, false⟩,
   ⟨65, 67, 2, 16, 7, 0, false⟩, ⟨67, 69, 2, 15, 6, 0, false⟩, ⟨69, 71, 2, 14, 6, 0, false⟩,
   ⟨71, 73, 2, 13, 6, 0, false⟩, ⟨73, 75, 2, 12, 5, 0, false⟩, ⟨75, 77, 2, 11, 5, 0, false⟩,
   ⟨77, 79, 2, 10, 5, 0, false⟩, ⟨79, 81, 2, 9, 5, 0, false⟩, ⟨81, 83, 2, 8, 5, 0, false⟩,
   ⟨83, 85, 2, 7, 5, 0, false⟩, ⟨85, 87, 2, 6, 4, 0, false⟩, ⟨87, 89, 2, 5, 4, 0, false⟩,
   ⟨89, 93, 2, 4, 4, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp123_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 21 48 1 96 2 88 4 pcp123_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od21_s0_34 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od21_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 21
        88 4 96 2) :=
  pcp123_oddSeg 21 88 4 (by decide) 96 2 (by decide)
    pcp123_od21_s0_boxes rfl pcp123_od21_s0_ok

theorem pcp123_od22_s0_0 :
    pcp123_odBoxOk 22
      ⟨92, 93, 4, 25, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_1 :
    pcp123_odBoxOk 22
      ⟨93, 95, 4, 25, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_2 :
    pcp123_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_3 :
    pcp123_odBoxOk 22
      ⟨97, 99, 4, 24, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_4 :
    pcp123_odBoxOk 22
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_5 :
    pcp123_odBoxOk 22
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_6 :
    pcp123_odBoxOk 22
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_7 :
    pcp123_odBoxOk 22
      ⟨105, 109, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_8 :
    pcp123_odBoxOk 22
      ⟨109, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_9 :
    pcp123_odBoxOk 22
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_10 :
    pcp123_odBoxOk 22
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_11 :
    pcp123_odBoxOk 22
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_12 :
    pcp123_odBoxOk 22
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_13 :
    pcp123_odBoxOk 22
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_14 :
    pcp123_odBoxOk 22
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_15 :
    pcp123_odBoxOk 22
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_16 :
    pcp123_odBoxOk 22
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_17 :
    pcp123_odBoxOk 22
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_18 :
    pcp123_odBoxOk 22
      ⟨149, 153, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_19 :
    pcp123_odBoxOk 22
      ⟨153, 161, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_20 :
    pcp123_odBoxOk 22
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_21 :
    pcp123_odBoxOk 22
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_22 :
    pcp123_odBoxOk 22
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od22_s0_23 :
    pcp123_odBoxOk 22
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od22_s0_boxes : List OddFastBox :=
  [⟨92, 93, 4, 25, 6, 1, true⟩, ⟨93, 95, 4, 25, 7, 4, true⟩, ⟨95, 97, 4, 25, 7, 1, false⟩,
   ⟨97, 99, 4, 24, 9, 0, false⟩, ⟨99, 101, 4, 24, 6, 0, false⟩, ⟨101, 103, 4, 23, 6, 0, false⟩,
   ⟨103, 105, 4, 23, 5, 0, false⟩, ⟨105, 109, 4, 22, 8, 1, false⟩, ⟨109, 113, 4, 21, 7, 0, false⟩,
   ⟨113, 117, 4, 20, 6, 0, false⟩, ⟨117, 121, 4, 19, 5, 0, false⟩, ⟨121, 125, 4, 18, 5, 0, false⟩,
   ⟨125, 129, 4, 17, 5, 0, false⟩, ⟨129, 133, 4, 16, 5, 0, false⟩, ⟨133, 137, 4, 15, 5, 0, false⟩,
   ⟨137, 141, 4, 14, 5, 0, false⟩, ⟨141, 145, 4, 13, 5, 0, false⟩, ⟨145, 149, 4, 12, 5, 0, false⟩,
   ⟨149, 153, 4, 11, 4, 0, false⟩, ⟨153, 161, 4, 10, 7, 0, false⟩, ⟨161, 169, 4, 8, 6, 0, false⟩,
   ⟨169, 177, 4, 6, 5, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩, ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp123_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 22 48 1 384 8 92 4 pcp123_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od22_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od22_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 22
        92 4 384 8) :=
  pcp123_oddSeg 22 92 4 (by decide) 384 8 (by decide)
    pcp123_od22_s0_boxes rfl pcp123_od22_s0_ok

theorem pcp123_od23_s0_0 :
    pcp123_odBoxOk 23
      ⟨48, 49, 2, 24, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_1 :
    pcp123_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_2 :
    pcp123_odBoxOk 23
      ⟨99, 101, 4, 24, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_3 :
    pcp123_odBoxOk 23
      ⟨101, 103, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_4 :
    pcp123_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_5 :
    pcp123_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_6 :
    pcp123_odBoxOk 23
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_7 :
    pcp123_odBoxOk 23
      ⟨109, 111, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_8 :
    pcp123_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_9 :
    pcp123_odBoxOk 23
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_10 :
    pcp123_odBoxOk 23
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_11 :
    pcp123_odBoxOk 23
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_12 :
    pcp123_odBoxOk 23
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_13 :
    pcp123_odBoxOk 23
      ⟨121, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_14 :
    pcp123_odBoxOk 23
      ⟨123, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_15 :
    pcp123_odBoxOk 23
      ⟨125, 129, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_16 :
    pcp123_odBoxOk 23
      ⟨129, 133, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_17 :
    pcp123_odBoxOk 23
      ⟨133, 137, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_18 :
    pcp123_odBoxOk 23
      ⟨137, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_19 :
    pcp123_odBoxOk 23
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_20 :
    pcp123_odBoxOk 23
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_21 :
    pcp123_odBoxOk 23
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_22 :
    pcp123_odBoxOk 23
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_23 :
    pcp123_odBoxOk 23
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_24 :
    pcp123_odBoxOk 23
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_25 :
    pcp123_odBoxOk 23
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_26 :
    pcp123_odBoxOk 23
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_27 :
    pcp123_odBoxOk 23
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_28 :
    pcp123_odBoxOk 23
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_29 :
    pcp123_odBoxOk 23
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od23_s0_30 :
    pcp123_odBoxOk 23
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 8, 1, true⟩, ⟨98, 99, 4, 24, 6, 1, false⟩, ⟨99, 101, 4, 24, 9, 1, false⟩,
   ⟨101, 103, 4, 23, 7, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩, ⟨105, 107, 4, 22, 6, 1, false⟩,
   ⟨107, 109, 4, 22, 7, 0, false⟩, ⟨109, 111, 4, 21, 7, 0, false⟩, ⟨111, 113, 4, 21, 6, 0, false⟩,
   ⟨113, 115, 4, 20, 6, 0, false⟩, ⟨115, 117, 4, 20, 6, 0, false⟩, ⟨117, 119, 4, 19, 6, 0, false⟩,
   ⟨119, 121, 4, 19, 6, 0, false⟩, ⟨121, 123, 4, 18, 5, 0, false⟩, ⟨123, 125, 4, 18, 5, 0, false⟩,
   ⟨125, 129, 4, 17, 8, 1, false⟩, ⟨129, 133, 4, 16, 7, 1, false⟩, ⟨133, 137, 4, 15, 8, 0, false⟩,
   ⟨137, 141, 4, 14, 7, 0, false⟩, ⟨141, 145, 4, 13, 6, 0, false⟩, ⟨145, 149, 4, 12, 6, 0, false⟩,
   ⟨149, 153, 4, 11, 6, 0, false⟩, ⟨153, 157, 4, 10, 5, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩,
   ⟨161, 165, 4, 8, 5, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩,
   ⟨173, 177, 4, 5, 4, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp123_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 23 48 1 192 4 48 2 pcp123_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od23_s0_30 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od23_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 23
        48 2 192 4) :=
  pcp123_oddSeg 23 48 2 (by decide) 192 4 (by decide)
    pcp123_od23_s0_boxes rfl pcp123_od23_s0_ok

theorem pcp123_od24_s0_0 :
    pcp123_odBoxOk 24
      ⟨50, 51, 2, 23, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_1 :
    pcp123_odBoxOk 24
      ⟨102, 103, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_2 :
    pcp123_odBoxOk 24
      ⟨103, 105, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_3 :
    pcp123_odBoxOk 24
      ⟨105, 107, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_4 :
    pcp123_odBoxOk 24
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_5 :
    pcp123_odBoxOk 24
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_6 :
    pcp123_odBoxOk 24
      ⟨111, 115, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_7 :
    pcp123_odBoxOk 24
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_8 :
    pcp123_odBoxOk 24
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_9 :
    pcp123_odBoxOk 24
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_10 :
    pcp123_odBoxOk 24
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_11 :
    pcp123_odBoxOk 24
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_12 :
    pcp123_odBoxOk 24
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_13 :
    pcp123_odBoxOk 24
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_14 :
    pcp123_odBoxOk 24
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_15 :
    pcp123_odBoxOk 24
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_16 :
    pcp123_odBoxOk 24
      ⟨151, 159, 4, 11, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_17 :
    pcp123_odBoxOk 24
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_18 :
    pcp123_odBoxOk 24
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_19 :
    pcp123_odBoxOk 24
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od24_s0_20 :
    pcp123_odBoxOk 24
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp123_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 8, 4, true⟩, ⟨102, 103, 4, 23, 8, 0, false⟩, ⟨103, 105, 4, 23, 7, 1, false⟩,
   ⟨105, 107, 4, 22, 7, 0, false⟩, ⟨107, 109, 4, 22, 6, 0, false⟩, ⟨109, 111, 4, 21, 5, 0, false⟩,
   ⟨111, 115, 4, 21, 7, 1, false⟩, ⟨115, 119, 4, 20, 6, 0, false⟩, ⟨119, 123, 4, 19, 6, 0, false⟩,
   ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩, ⟨131, 135, 4, 16, 5, 0, false⟩,
   ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩, ⟨143, 147, 4, 13, 5, 0, false⟩,
   ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 159, 4, 11, 9, 0, false⟩, ⟨159, 167, 4, 9, 6, 0, false⟩,
   ⟨167, 175, 4, 7, 5, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp123_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 24 48 1 192 4 50 2 pcp123_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od24_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od24_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 24
        50 2 192 4) :=
  pcp123_oddSeg 24 50 2 (by decide) 192 4 (by decide)
    pcp123_od24_s0_boxes rfl pcp123_od24_s0_ok

theorem pcp123_od25_s0_0 :
    pcp123_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_1 :
    pcp123_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_2 :
    pcp123_odBoxOk 25
      ⟨107, 109, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_3 :
    pcp123_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_4 :
    pcp123_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_5 :
    pcp123_odBoxOk 25
      ⟨113, 115, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_6 :
    pcp123_odBoxOk 25
      ⟨115, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_7 :
    pcp123_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_8 :
    pcp123_odBoxOk 25
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_9 :
    pcp123_odBoxOk 25
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_10 :
    pcp123_odBoxOk 25
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_11 :
    pcp123_odBoxOk 25
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_12 :
    pcp123_odBoxOk 25
      ⟨127, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_13 :
    pcp123_odBoxOk 25
      ⟨129, 133, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_14 :
    pcp123_odBoxOk 25
      ⟨133, 137, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_15 :
    pcp123_odBoxOk 25
      ⟨137, 141, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_16 :
    pcp123_odBoxOk 25
      ⟨141, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_17 :
    pcp123_odBoxOk 25
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_18 :
    pcp123_odBoxOk 25
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_19 :
    pcp123_odBoxOk 25
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_20 :
    pcp123_odBoxOk 25
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_21 :
    pcp123_odBoxOk 25
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_22 :
    pcp123_odBoxOk 25
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_23 :
    pcp123_odBoxOk 25
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_24 :
    pcp123_odBoxOk 25
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_25 :
    pcp123_odBoxOk 25
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_26 :
    pcp123_odBoxOk 25
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od25_s0_27 :
    pcp123_odBoxOk 25
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 7, 1, true⟩, ⟨106, 107, 4, 22, 6, 1, false⟩, ⟨107, 109, 4, 22, 8, 1, false⟩,
   ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩, ⟨113, 115, 4, 20, 7, 0, false⟩,
   ⟨115, 117, 4, 20, 7, 0, false⟩, ⟨117, 119, 4, 19, 6, 0, false⟩, ⟨119, 121, 4, 19, 6, 0, false⟩,
   ⟨121, 123, 4, 18, 6, 0, false⟩, ⟨123, 125, 4, 18, 6, 0, false⟩, ⟨125, 127, 4, 17, 6, 0, false⟩,
   ⟨127, 129, 4, 17, 5, 0, false⟩, ⟨129, 133, 4, 16, 8, 1, false⟩, ⟨133, 137, 4, 15, 7, 1, false⟩,
   ⟨137, 141, 4, 14, 7, 1, false⟩, ⟨141, 145, 4, 13, 7, 0, false⟩, ⟨145, 149, 4, 12, 6, 0, false⟩,
   ⟨149, 153, 4, 11, 6, 0, false⟩, ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 6, 0, false⟩,
   ⟨161, 165, 4, 8, 5, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp123_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 25 48 1 192 4 52 2 pcp123_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od25_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od25_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 25
        52 2 192 4) :=
  pcp123_oddSeg 25 52 2 (by decide) 192 4 (by decide)
    pcp123_od25_s0_boxes rfl pcp123_od25_s0_ok

theorem pcp123_od26_s0_0 :
    pcp123_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp123_od26_s0_1 :
    pcp123_odBoxOk 26
      ⟨55, 56, 2, 21, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od26_s0_2 :
    pcp123_odBoxOk 26
      ⟨56, 57, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od26_s0_3 :
    pcp123_odBoxOk 26
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od26_s0_4 :
    pcp123_odBoxOk 26
      ⟨29, 30, 1, 19, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od26_s0_5 :
    pcp123_odBoxOk 26
      ⟨30, 31, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od26_s0_6 :
    pcp123_odBoxOk 26
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od26_s0_7 :
    pcp123_odBoxOk 26
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od26_s0_8 :
    pcp123_odBoxOk 26
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od26_s0_9 :
    pcp123_odBoxOk 26
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od26_s0_10 :
    pcp123_odBoxOk 26
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od26_s0_11 :
    pcp123_odBoxOk 26
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od26_s0_12 :
    pcp123_odBoxOk 26
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od26_s0_13 :
    pcp123_odBoxOk 26
      ⟨38, 40, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od26_s0_14 :
    pcp123_odBoxOk 26
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od26_s0_15 :
    pcp123_odBoxOk 26
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od26_s0_16 :
    pcp123_odBoxOk 26
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od26_s0_17 :
    pcp123_odBoxOk 26
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 7, 4, true⟩, ⟨55, 56, 2, 21, 10, 1, false⟩, ⟨56, 57, 2, 20, 7, 0, false⟩,
   ⟨57, 58, 2, 20, 6, 0, false⟩, ⟨29, 30, 1, 19, 9, 1, false⟩, ⟨30, 31, 1, 18, 7, 0, false⟩,
   ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 33, 1, 16, 6, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩,
   ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 40, 1, 10, 8, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp123_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 26 48 1 48 1 54 2 pcp123_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od26_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od26_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od26_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od26_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 26
        54 2 48 1) :=
  pcp123_oddSeg 26 54 2 (by decide) 48 1 (by decide)
    pcp123_od26_s0_boxes rfl pcp123_od26_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
