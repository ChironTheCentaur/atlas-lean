/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP121Core

/-!
# Parent Odd Continuum Chunk 13 for `[2057/4000,103/200]x[1089/800,273/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp121_od19_s0_0 :
    pcp121_odBoxOk 19
      ⟨40, 41, 2, 28, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_1 :
    pcp121_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_2 :
    pcp121_odBoxOk 19
      ⟨83, 84, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_3 :
    pcp121_odBoxOk 19
      ⟨42, 43, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_4 :
    pcp121_odBoxOk 19
      ⟨43, 44, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_5 :
    pcp121_odBoxOk 19
      ⟨44, 45, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_6 :
    pcp121_odBoxOk 19
      ⟨45, 46, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_7 :
    pcp121_odBoxOk 19
      ⟨46, 47, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_8 :
    pcp121_odBoxOk 19
      ⟨47, 48, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_9 :
    pcp121_odBoxOk 19
      ⟨48, 49, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_10 :
    pcp121_odBoxOk 19
      ⟨49, 50, 2, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_11 :
    pcp121_odBoxOk 19
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_12 :
    pcp121_odBoxOk 19
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_13 :
    pcp121_odBoxOk 19
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_14 :
    pcp121_odBoxOk 19
      ⟨53, 55, 2, 22, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_15 :
    pcp121_odBoxOk 19
      ⟨55, 57, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_16 :
    pcp121_odBoxOk 19
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_17 :
    pcp121_odBoxOk 19
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_18 :
    pcp121_odBoxOk 19
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_19 :
    pcp121_odBoxOk 19
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_20 :
    pcp121_odBoxOk 19
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_21 :
    pcp121_odBoxOk 19
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_22 :
    pcp121_odBoxOk 19
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_23 :
    pcp121_odBoxOk 19
      ⟨71, 75, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_24 :
    pcp121_odBoxOk 19
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_25 :
    pcp121_odBoxOk 19
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_26 :
    pcp121_odBoxOk 19
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_27 :
    pcp121_odBoxOk 19
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od19_s0_28 :
    pcp121_odBoxOk 19
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp121_od19_s0_boxes : List OddFastBox :=
  [⟨40, 41, 2, 28, 9, 1, true⟩, ⟨82, 83, 4, 28, 6, 1, false⟩, ⟨83, 84, 4, 28, 5, 1, false⟩,
   ⟨42, 43, 2, 27, 7, 1, false⟩, ⟨43, 44, 2, 27, 7, 1, false⟩, ⟨44, 45, 2, 26, 7, 1, false⟩,
   ⟨45, 46, 2, 26, 6, 1, false⟩, ⟨46, 47, 2, 25, 6, 1, false⟩, ⟨47, 48, 2, 25, 6, 1, false⟩,
   ⟨48, 49, 2, 24, 6, 1, false⟩, ⟨49, 50, 2, 24, 5, 1, false⟩, ⟨50, 51, 2, 23, 6, 0, false⟩,
   ⟨51, 52, 2, 23, 6, 0, false⟩, ⟨52, 53, 2, 22, 5, 0, false⟩, ⟨53, 55, 2, 22, 8, 1, false⟩,
   ⟨55, 57, 2, 21, 6, 1, false⟩, ⟨57, 59, 2, 20, 6, 0, false⟩, ⟨59, 61, 2, 19, 6, 0, false⟩,
   ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 4, 0, false⟩, ⟨71, 75, 2, 13, 7, 1, false⟩,
   ⟨75, 79, 2, 11, 6, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩,
   ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp121_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 19 48 1 96 2 40 2 pcp121_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od19_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp121_od19_s0 :
    OnRect 2057 2060 5445 5460 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp121_alpha 48 1 19
        40 2 96 2) :=
  pcp121_oddSeg 19 40 2 (by decide) 96 2 (by decide)
    pcp121_od19_s0_boxes rfl pcp121_od19_s0_ok

theorem pcp121_od20_s0_0 :
    pcp121_odBoxOk 20
      ⟨42, 43, 2, 27, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_1 :
    pcp121_odBoxOk 20
      ⟨86, 87, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_2 :
    pcp121_odBoxOk 20
      ⟨87, 89, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_3 :
    pcp121_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_4 :
    pcp121_odBoxOk 20
      ⟨91, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_5 :
    pcp121_odBoxOk 20
      ⟨93, 97, 4, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_6 :
    pcp121_odBoxOk 20
      ⟨97, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_7 :
    pcp121_odBoxOk 20
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_8 :
    pcp121_odBoxOk 20
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_9 :
    pcp121_odBoxOk 20
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_10 :
    pcp121_odBoxOk 20
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_11 :
    pcp121_odBoxOk 20
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_12 :
    pcp121_odBoxOk 20
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_13 :
    pcp121_odBoxOk 20
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_14 :
    pcp121_odBoxOk 20
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_15 :
    pcp121_odBoxOk 20
      ⟨133, 141, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_16 :
    pcp121_odBoxOk 20
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_17 :
    pcp121_odBoxOk 20
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_18 :
    pcp121_odBoxOk 20
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_19 :
    pcp121_odBoxOk 20
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_20 :
    pcp121_odBoxOk 20
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od20_s0_21 :
    pcp121_odBoxOk 20
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp121_od20_s0_boxes : List OddFastBox :=
  [⟨42, 43, 2, 27, 8, 4, true⟩, ⟨86, 87, 4, 27, 5, 1, false⟩, ⟨87, 89, 4, 27, 6, 1, false⟩,
   ⟨89, 91, 4, 26, 6, 1, false⟩, ⟨91, 93, 4, 26, 7, 0, false⟩, ⟨93, 97, 4, 25, 8, 1, false⟩,
   ⟨97, 101, 4, 24, 6, 1, false⟩, ⟨101, 105, 4, 23, 6, 0, false⟩, ⟨105, 109, 4, 22, 6, 0, false⟩,
   ⟨109, 113, 4, 21, 5, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩, ⟨117, 121, 4, 19, 5, 0, false⟩,
   ⟨121, 125, 4, 18, 5, 0, false⟩, ⟨125, 129, 4, 17, 5, 0, false⟩, ⟨129, 133, 4, 16, 5, 0, false⟩,
   ⟨133, 141, 4, 15, 7, 1, false⟩, ⟨141, 149, 4, 13, 6, 0, false⟩, ⟨149, 157, 4, 11, 6, 0, false⟩,
   ⟨157, 165, 4, 9, 5, 0, false⟩, ⟨165, 173, 4, 7, 5, 0, false⟩, ⟨173, 181, 4, 5, 4, 0, false⟩,
   ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp121_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 20 48 1 192 4 42 2 pcp121_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od20_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp121_od20_s0 :
    OnRect 2057 2060 5445 5460 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp121_alpha 48 1 20
        42 2 192 4) :=
  pcp121_oddSeg 20 42 2 (by decide) 192 4 (by decide)
    pcp121_od20_s0_boxes rfl pcp121_od20_s0_ok

theorem pcp121_od21_s0_0 :
    pcp121_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_1 :
    pcp121_odBoxOk 21
      ⟨90, 91, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_2 :
    pcp121_odBoxOk 21
      ⟨91, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_3 :
    pcp121_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_4 :
    pcp121_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_5 :
    pcp121_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_6 :
    pcp121_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_7 :
    pcp121_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_8 :
    pcp121_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_9 :
    pcp121_odBoxOk 21
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_10 :
    pcp121_odBoxOk 21
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_11 :
    pcp121_odBoxOk 21
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_12 :
    pcp121_odBoxOk 21
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_13 :
    pcp121_odBoxOk 21
      ⟨113, 117, 4, 20, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_14 :
    pcp121_odBoxOk 21
      ⟨117, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_15 :
    pcp121_odBoxOk 21
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_16 :
    pcp121_odBoxOk 21
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_17 :
    pcp121_odBoxOk 21
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_18 :
    pcp121_odBoxOk 21
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_19 :
    pcp121_odBoxOk 21
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_20 :
    pcp121_odBoxOk 21
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_21 :
    pcp121_odBoxOk 21
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_22 :
    pcp121_odBoxOk 21
      ⟨149, 157, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_23 :
    pcp121_odBoxOk 21
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_24 :
    pcp121_odBoxOk 21
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_25 :
    pcp121_odBoxOk 21
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od21_s0_26 :
    pcp121_odBoxOk 21
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp121_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 7, 1, true⟩, ⟨90, 91, 4, 26, 5, 1, false⟩, ⟨91, 93, 4, 26, 7, 1, false⟩,
   ⟨93, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 6, 1, false⟩, ⟨97, 99, 4, 24, 6, 1, false⟩,
   ⟨99, 101, 4, 24, 6, 1, false⟩, ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩,
   ⟨105, 107, 4, 22, 6, 1, false⟩, ⟨107, 109, 4, 22, 7, 0, false⟩, ⟨109, 111, 4, 21, 6, 0, false⟩,
   ⟨111, 113, 4, 21, 6, 0, false⟩, ⟨113, 117, 4, 20, 8, 1, false⟩, ⟨117, 121, 4, 19, 6, 1, false⟩,
   ⟨121, 125, 4, 18, 6, 0, false⟩, ⟨125, 129, 4, 17, 6, 0, false⟩, ⟨129, 133, 4, 16, 5, 0, false⟩,
   ⟨133, 137, 4, 15, 5, 0, false⟩, ⟨137, 141, 4, 14, 5, 0, false⟩, ⟨141, 145, 4, 13, 5, 0, false⟩,
   ⟨145, 149, 4, 12, 5, 0, false⟩, ⟨149, 157, 4, 11, 7, 1, false⟩, ⟨157, 165, 4, 9, 6, 0, false⟩,
   ⟨165, 173, 4, 7, 5, 0, false⟩, ⟨173, 181, 4, 5, 5, 0, false⟩, ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp121_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 21 48 1 192 4 44 2 pcp121_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od21_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp121_od21_s0 :
    OnRect 2057 2060 5445 5460 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp121_alpha 48 1 21
        44 2 192 4) :=
  pcp121_oddSeg 21 44 2 (by decide) 192 4 (by decide)
    pcp121_od21_s0_boxes rfl pcp121_od21_s0_ok

theorem pcp121_od22_s0_0 :
    pcp121_odBoxOk 22
      ⟨46, 47, 2, 25, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp121_od22_s0_1 :
    pcp121_odBoxOk 22
      ⟨47, 48, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od22_s0_2 :
    pcp121_odBoxOk 22
      ⟨48, 49, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od22_s0_3 :
    pcp121_odBoxOk 22
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od22_s0_4 :
    pcp121_odBoxOk 22
      ⟨25, 26, 1, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od22_s0_5 :
    pcp121_odBoxOk 22
      ⟨26, 27, 1, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od22_s0_6 :
    pcp121_odBoxOk 22
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od22_s0_7 :
    pcp121_odBoxOk 22
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od22_s0_8 :
    pcp121_odBoxOk 22
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od22_s0_9 :
    pcp121_odBoxOk 22
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od22_s0_10 :
    pcp121_odBoxOk 22
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od22_s0_11 :
    pcp121_odBoxOk 22
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od22_s0_12 :
    pcp121_odBoxOk 22
      ⟨33, 35, 1, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od22_s0_13 :
    pcp121_odBoxOk 22
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od22_s0_14 :
    pcp121_odBoxOk 22
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od22_s0_15 :
    pcp121_odBoxOk 22
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od22_s0_16 :
    pcp121_odBoxOk 22
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od22_s0_17 :
    pcp121_odBoxOk 22
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od22_s0_18 :
    pcp121_odBoxOk 22
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp121_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 8, 4, true⟩, ⟨47, 48, 2, 25, 8, 1, false⟩, ⟨48, 49, 2, 24, 6, 1, false⟩,
   ⟨49, 50, 2, 24, 6, 0, false⟩, ⟨25, 26, 1, 23, 7, 1, false⟩, ⟨26, 27, 1, 22, 7, 0, false⟩,
   ⟨27, 28, 1, 21, 6, 0, false⟩, ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 30, 1, 19, 5, 0, false⟩,
   ⟨30, 31, 1, 18, 5, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩,
   ⟨33, 35, 1, 15, 7, 1, false⟩, ⟨35, 37, 1, 13, 6, 0, false⟩, ⟨37, 39, 1, 11, 6, 0, false⟩,
   ⟨39, 41, 1, 9, 5, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 4, 0, false⟩,
   ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp121_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 22 48 1 48 1 46 2 pcp121_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od22_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp121_od22_s0 :
    OnRect 2057 2060 5445 5460 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp121_alpha 48 1 22
        46 2 48 1) :=
  pcp121_oddSeg 22 46 2 (by decide) 48 1 (by decide)
    pcp121_od22_s0_boxes rfl pcp121_od22_s0_ok

theorem pcp121_od23_s0_0 :
    pcp121_odBoxOk 23
      ⟨48, 49, 2, 24, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_1 :
    pcp121_odBoxOk 23
      ⟨98, 99, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_2 :
    pcp121_odBoxOk 23
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_3 :
    pcp121_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_4 :
    pcp121_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_5 :
    pcp121_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_6 :
    pcp121_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_7 :
    pcp121_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_8 :
    pcp121_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_9 :
    pcp121_odBoxOk 23
      ⟨113, 115, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_10 :
    pcp121_odBoxOk 23
      ⟨115, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_11 :
    pcp121_odBoxOk 23
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_12 :
    pcp121_odBoxOk 23
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_13 :
    pcp121_odBoxOk 23
      ⟨121, 125, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_14 :
    pcp121_odBoxOk 23
      ⟨125, 129, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_15 :
    pcp121_odBoxOk 23
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_16 :
    pcp121_odBoxOk 23
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_17 :
    pcp121_odBoxOk 23
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_18 :
    pcp121_odBoxOk 23
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_19 :
    pcp121_odBoxOk 23
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_20 :
    pcp121_odBoxOk 23
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_21 :
    pcp121_odBoxOk 23
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_22 :
    pcp121_odBoxOk 23
      ⟨157, 165, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_23 :
    pcp121_odBoxOk 23
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_24 :
    pcp121_odBoxOk 23
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od23_s0_25 :
    pcp121_odBoxOk 23
      ⟨181, 192, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
def pcp121_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 8, 0, true⟩, ⟨98, 99, 4, 24, 5, 1, false⟩, ⟨99, 101, 4, 24, 7, 1, false⟩,
   ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩, ⟨105, 107, 4, 22, 6, 1, false⟩,
   ⟨107, 109, 4, 22, 6, 1, false⟩, ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩,
   ⟨113, 115, 4, 20, 5, 1, false⟩, ⟨115, 117, 4, 20, 7, 0, false⟩, ⟨117, 119, 4, 19, 6, 0, false⟩,
   ⟨119, 121, 4, 19, 6, 0, false⟩, ⟨121, 125, 4, 18, 7, 1, false⟩, ⟨125, 129, 4, 17, 6, 1, false⟩,
   ⟨129, 133, 4, 16, 6, 0, false⟩, ⟨133, 137, 4, 15, 6, 0, false⟩, ⟨137, 141, 4, 14, 5, 0, false⟩,
   ⟨141, 145, 4, 13, 5, 0, false⟩, ⟨145, 149, 4, 12, 5, 0, false⟩, ⟨149, 153, 4, 11, 5, 0, false⟩,
   ⟨153, 157, 4, 10, 5, 0, false⟩, ⟨157, 165, 4, 9, 7, 0, false⟩, ⟨165, 173, 4, 7, 6, 0, false⟩,
   ⟨173, 181, 4, 5, 5, 0, false⟩, ⟨181, 192, 4, 3, 3, 1, false⟩]
theorem pcp121_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 23 48 1 192 4 48 2 pcp121_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od23_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp121_od23_s0 :
    OnRect 2057 2060 5445 5460 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp121_alpha 48 1 23
        48 2 192 4) :=
  pcp121_oddSeg 23 48 2 (by decide) 192 4 (by decide)
    pcp121_od23_s0_boxes rfl pcp121_od23_s0_ok

theorem pcp121_od24_s0_0 :
    pcp121_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp121_od24_s0_1 :
    pcp121_odBoxOk 24
      ⟨51, 52, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od24_s0_2 :
    pcp121_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od24_s0_3 :
    pcp121_odBoxOk 24
      ⟨53, 55, 2, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od24_s0_4 :
    pcp121_odBoxOk 24
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od24_s0_5 :
    pcp121_odBoxOk 24
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od24_s0_6 :
    pcp121_odBoxOk 24
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od24_s0_7 :
    pcp121_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od24_s0_8 :
    pcp121_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od24_s0_9 :
    pcp121_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od24_s0_10 :
    pcp121_odBoxOk 24
      ⟨67, 71, 2, 15, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od24_s0_11 :
    pcp121_odBoxOk 24
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od24_s0_12 :
    pcp121_odBoxOk 24
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od24_s0_13 :
    pcp121_odBoxOk 24
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od24_s0_14 :
    pcp121_odBoxOk 24
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od24_s0_15 :
    pcp121_odBoxOk 24
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od24_s0_16 :
    pcp121_odBoxOk 24
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp121_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 7, 4, true⟩, ⟨51, 52, 2, 23, 7, 1, false⟩, ⟨52, 53, 2, 22, 6, 0, false⟩,
   ⟨53, 55, 2, 22, 7, 1, false⟩, ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 6, 0, false⟩,
   ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩,
   ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 71, 2, 15, 8, 0, false⟩, ⟨71, 75, 2, 13, 6, 0, false⟩,
   ⟨75, 79, 2, 11, 6, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩,
   ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp121_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 24 48 1 96 2 50 2 pcp121_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od24_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp121_od24_s0 :
    OnRect 2057 2060 5445 5460 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp121_alpha 48 1 24
        50 2 96 2) :=
  pcp121_oddSeg 24 50 2 (by decide) 96 2 (by decide)
    pcp121_od24_s0_boxes rfl pcp121_od24_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
