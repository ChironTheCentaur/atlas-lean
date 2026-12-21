/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP117Core

/-!
# Parent Odd Continuum Chunk 13 for `[1021/2000,64/125]x[253/200,127/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp117_od19_s0_0 :
    pcp117_odBoxOk 19
      ⟨40, 41, 2, 28, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_1 :
    pcp117_odBoxOk 19
      ⟨82, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_2 :
    pcp117_odBoxOk 19
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_3 :
    pcp117_odBoxOk 19
      ⟨85, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_4 :
    pcp117_odBoxOk 19
      ⟨87, 89, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_5 :
    pcp117_odBoxOk 19
      ⟨89, 91, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_6 :
    pcp117_odBoxOk 19
      ⟨91, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_7 :
    pcp117_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_8 :
    pcp117_odBoxOk 19
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_9 :
    pcp117_odBoxOk 19
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_10 :
    pcp117_odBoxOk 19
      ⟨99, 101, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_11 :
    pcp117_odBoxOk 19
      ⟨101, 103, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_12 :
    pcp117_odBoxOk 19
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_13 :
    pcp117_odBoxOk 19
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_14 :
    pcp117_odBoxOk 19
      ⟨107, 111, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_15 :
    pcp117_odBoxOk 19
      ⟨111, 115, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_16 :
    pcp117_odBoxOk 19
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_17 :
    pcp117_odBoxOk 19
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_18 :
    pcp117_odBoxOk 19
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_19 :
    pcp117_odBoxOk 19
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_20 :
    pcp117_odBoxOk 19
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_21 :
    pcp117_odBoxOk 19
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_22 :
    pcp117_odBoxOk 19
      ⟨139, 147, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_23 :
    pcp117_odBoxOk 19
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_24 :
    pcp117_odBoxOk 19
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_25 :
    pcp117_odBoxOk 19
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_26 :
    pcp117_odBoxOk 19
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_27 :
    pcp117_odBoxOk 19
      ⟨358, 371, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od19_s0_28 :
    pcp117_odBoxOk 19
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp117_od19_s0_boxes : List OddFastBox :=
  [⟨40, 41, 2, 28, 8, 1, true⟩, ⟨82, 83, 4, 28, 5, 1, false⟩, ⟨83, 85, 4, 28, 6, 1, false⟩,
   ⟨85, 87, 4, 27, 6, 1, false⟩, ⟨87, 89, 4, 27, 6, 1, false⟩, ⟨89, 91, 4, 26, 7, 1, false⟩,
   ⟨91, 93, 4, 26, 7, 1, false⟩, ⟨93, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 6, 1, false⟩,
   ⟨97, 99, 4, 24, 6, 1, false⟩, ⟨99, 101, 4, 24, 5, 1, false⟩, ⟨101, 103, 4, 23, 5, 1, false⟩,
   ⟨103, 105, 4, 23, 6, 0, false⟩, ⟨105, 107, 4, 22, 5, 0, false⟩, ⟨107, 111, 4, 22, 6, 1, false⟩,
   ⟨111, 115, 4, 21, 7, 0, false⟩, ⟨115, 119, 4, 20, 6, 0, false⟩, ⟨119, 123, 4, 19, 5, 0, false⟩,
   ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩, ⟨131, 135, 4, 16, 4, 0, false⟩,
   ⟨135, 139, 4, 15, 4, 0, false⟩, ⟨139, 147, 4, 14, 7, 0, false⟩, ⟨147, 155, 4, 12, 6, 0, false⟩,
   ⟨155, 163, 4, 10, 5, 0, false⟩, ⟨163, 171, 4, 8, 5, 0, false⟩, ⟨171, 179, 4, 6, 4, 0, false⟩,
   ⟨358, 371, 8, 4, 3, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp117_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp117_pPos pcp117_pNeg pcp117_pPosCol pcp117_pNegCol
      1021 1024 2530 2540 2000 19 48 1 384 8 40 2 pcp117_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od19_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp117_od19_s0 :
    OnRect 1021 1024 2530 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp117_alpha 48 1 19
        40 2 384 8) :=
  pcp117_oddSeg 19 40 2 (by decide) 384 8 (by decide)
    pcp117_od19_s0_boxes rfl pcp117_od19_s0_ok

theorem pcp117_od20_s0_0 :
    pcp117_odBoxOk 20
      ⟨42, 43, 2, 27, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp117_od20_s0_1 :
    pcp117_odBoxOk 20
      ⟨43, 44, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od20_s0_2 :
    pcp117_odBoxOk 20
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od20_s0_3 :
    pcp117_odBoxOk 20
      ⟨45, 47, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od20_s0_4 :
    pcp117_odBoxOk 20
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od20_s0_5 :
    pcp117_odBoxOk 20
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od20_s0_6 :
    pcp117_odBoxOk 20
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od20_s0_7 :
    pcp117_odBoxOk 20
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od20_s0_8 :
    pcp117_odBoxOk 20
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od20_s0_9 :
    pcp117_odBoxOk 20
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od20_s0_10 :
    pcp117_odBoxOk 20
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od20_s0_11 :
    pcp117_odBoxOk 20
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od20_s0_12 :
    pcp117_odBoxOk 20
      ⟨63, 67, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od20_s0_13 :
    pcp117_odBoxOk 20
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od20_s0_14 :
    pcp117_odBoxOk 20
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od20_s0_15 :
    pcp117_odBoxOk 20
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od20_s0_16 :
    pcp117_odBoxOk 20
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od20_s0_17 :
    pcp117_odBoxOk 20
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od20_s0_18 :
    pcp117_odBoxOk 20
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od20_s0_19 :
    pcp117_odBoxOk 20
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp117_od20_s0_boxes : List OddFastBox :=
  [⟨42, 43, 2, 27, 8, 4, true⟩, ⟨43, 44, 2, 27, 7, 1, false⟩, ⟨44, 45, 2, 26, 6, 0, false⟩,
   ⟨45, 47, 2, 26, 7, 1, false⟩, ⟨47, 49, 2, 25, 6, 0, false⟩, ⟨49, 51, 2, 24, 6, 0, false⟩,
   ⟨51, 53, 2, 23, 6, 0, false⟩, ⟨53, 55, 2, 22, 5, 0, false⟩, ⟨55, 57, 2, 21, 5, 0, false⟩,
   ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩,
   ⟨63, 67, 2, 17, 7, 1, false⟩, ⟨67, 71, 2, 15, 6, 0, false⟩, ⟨71, 75, 2, 13, 6, 0, false⟩,
   ⟨75, 79, 2, 11, 5, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩,
   ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp117_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp117_pPos pcp117_pNeg pcp117_pPosCol pcp117_pNegCol
      1021 1024 2530 2540 2000 20 48 1 96 2 42 2 pcp117_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od20_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp117_od20_s0 :
    OnRect 1021 1024 2530 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp117_alpha 48 1 20
        42 2 96 2) :=
  pcp117_oddSeg 20 42 2 (by decide) 96 2 (by decide)
    pcp117_od20_s0_boxes rfl pcp117_od20_s0_ok

theorem pcp117_od21_s0_0 :
    pcp117_odBoxOk 21
      ⟨44, 45, 2, 26, 9, 0, true⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_1 :
    pcp117_odBoxOk 21
      ⟨45, 46, 2, 26, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_2 :
    pcp117_odBoxOk 21
      ⟨46, 47, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_3 :
    pcp117_odBoxOk 21
      ⟨47, 48, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_4 :
    pcp117_odBoxOk 21
      ⟨48, 49, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_5 :
    pcp117_odBoxOk 21
      ⟨49, 50, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_6 :
    pcp117_odBoxOk 21
      ⟨50, 51, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_7 :
    pcp117_odBoxOk 21
      ⟨51, 52, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_8 :
    pcp117_odBoxOk 21
      ⟨52, 53, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_9 :
    pcp117_odBoxOk 21
      ⟨53, 54, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_10 :
    pcp117_odBoxOk 21
      ⟨54, 55, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_11 :
    pcp117_odBoxOk 21
      ⟨55, 56, 2, 21, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_12 :
    pcp117_odBoxOk 21
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_13 :
    pcp117_odBoxOk 21
      ⟨57, 59, 2, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_14 :
    pcp117_odBoxOk 21
      ⟨59, 61, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_15 :
    pcp117_odBoxOk 21
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_16 :
    pcp117_odBoxOk 21
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_17 :
    pcp117_odBoxOk 21
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_18 :
    pcp117_odBoxOk 21
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_19 :
    pcp117_odBoxOk 21
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_20 :
    pcp117_odBoxOk 21
      ⟨71, 75, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_21 :
    pcp117_odBoxOk 21
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_22 :
    pcp117_odBoxOk 21
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_23 :
    pcp117_odBoxOk 21
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_24 :
    pcp117_odBoxOk 21
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od21_s0_25 :
    pcp117_odBoxOk 21
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp117_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 9, 0, true⟩, ⟨45, 46, 2, 26, 9, 1, false⟩, ⟨46, 47, 2, 25, 6, 1, false⟩,
   ⟨47, 48, 2, 25, 6, 1, false⟩, ⟨48, 49, 2, 24, 6, 1, false⟩, ⟨49, 50, 2, 24, 6, 1, false⟩,
   ⟨50, 51, 2, 23, 6, 1, false⟩, ⟨51, 52, 2, 23, 6, 1, false⟩, ⟨52, 53, 2, 22, 6, 1, false⟩,
   ⟨53, 54, 2, 22, 5, 1, false⟩, ⟨54, 55, 2, 21, 5, 1, false⟩, ⟨55, 56, 2, 21, 9, 0, false⟩,
   ⟨56, 57, 2, 20, 6, 0, false⟩, ⟨57, 59, 2, 20, 7, 1, false⟩, ⟨59, 61, 2, 19, 7, 0, false⟩,
   ⟨61, 63, 2, 18, 6, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 75, 2, 13, 7, 1, false⟩,
   ⟨75, 79, 2, 11, 6, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩,
   ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp117_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp117_pPos pcp117_pNeg pcp117_pPosCol pcp117_pNegCol
      1021 1024 2530 2540 2000 21 48 1 96 2 44 2 pcp117_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od21_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp117_od21_s0 :
    OnRect 1021 1024 2530 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp117_alpha 48 1 21
        44 2 96 2) :=
  pcp117_oddSeg 21 44 2 (by decide) 96 2 (by decide)
    pcp117_od21_s0_boxes rfl pcp117_od21_s0_ok

theorem pcp117_od22_s0_0 :
    pcp117_odBoxOk 22
      ⟨46, 47, 2, 25, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp117_od22_s0_1 :
    pcp117_odBoxOk 22
      ⟨47, 48, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od22_s0_2 :
    pcp117_odBoxOk 22
      ⟨24, 25, 1, 24, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od22_s0_3 :
    pcp117_odBoxOk 22
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od22_s0_4 :
    pcp117_odBoxOk 22
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od22_s0_5 :
    pcp117_odBoxOk 22
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od22_s0_6 :
    pcp117_odBoxOk 22
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od22_s0_7 :
    pcp117_odBoxOk 22
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od22_s0_8 :
    pcp117_odBoxOk 22
      ⟨30, 32, 1, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od22_s0_9 :
    pcp117_odBoxOk 22
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od22_s0_10 :
    pcp117_odBoxOk 22
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od22_s0_11 :
    pcp117_odBoxOk 22
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od22_s0_12 :
    pcp117_odBoxOk 22
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od22_s0_13 :
    pcp117_odBoxOk 22
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od22_s0_14 :
    pcp117_odBoxOk 22
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od22_s0_15 :
    pcp117_odBoxOk 22
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od22_s0_16 :
    pcp117_odBoxOk 22
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp117_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 7, 4, true⟩, ⟨47, 48, 2, 25, 6, 1, false⟩, ⟨24, 25, 1, 24, 9, 1, false⟩,
   ⟨25, 26, 1, 23, 6, 0, false⟩, ⟨26, 27, 1, 22, 6, 0, false⟩, ⟨27, 28, 1, 21, 5, 0, false⟩,
   ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 32, 1, 18, 8, 1, false⟩,
   ⟨32, 34, 1, 16, 7, 0, false⟩, ⟨34, 36, 1, 14, 6, 0, false⟩, ⟨36, 38, 1, 12, 6, 0, false⟩,
   ⟨38, 40, 1, 10, 5, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp117_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp117_pPos pcp117_pNeg pcp117_pPosCol pcp117_pNegCol
      1021 1024 2530 2540 2000 22 48 1 48 1 46 2 pcp117_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp117_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od22_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp117_od22_s0 :
    OnRect 1021 1024 2530 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp117_alpha 48 1 22
        46 2 48 1) :=
  pcp117_oddSeg 22 46 2 (by decide) 48 1 (by decide)
    pcp117_od22_s0_boxes rfl pcp117_od22_s0_ok

theorem pcp117_od23_s0_0 :
    pcp117_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_1 :
    pcp117_odBoxOk 23
      ⟨49, 50, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_2 :
    pcp117_odBoxOk 23
      ⟨50, 51, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_3 :
    pcp117_odBoxOk 23
      ⟨51, 52, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_4 :
    pcp117_odBoxOk 23
      ⟨52, 53, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_5 :
    pcp117_odBoxOk 23
      ⟨53, 54, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_6 :
    pcp117_odBoxOk 23
      ⟨54, 55, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_7 :
    pcp117_odBoxOk 23
      ⟨55, 56, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_8 :
    pcp117_odBoxOk 23
      ⟨56, 57, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_9 :
    pcp117_odBoxOk 23
      ⟨57, 58, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_10 :
    pcp117_odBoxOk 23
      ⟨58, 59, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_11 :
    pcp117_odBoxOk 23
      ⟨59, 60, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_12 :
    pcp117_odBoxOk 23
      ⟨30, 31, 1, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_13 :
    pcp117_odBoxOk 23
      ⟨31, 32, 1, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_14 :
    pcp117_odBoxOk 23
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_15 :
    pcp117_odBoxOk 23
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_16 :
    pcp117_odBoxOk 23
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_17 :
    pcp117_odBoxOk 23
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_18 :
    pcp117_odBoxOk 23
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_19 :
    pcp117_odBoxOk 23
      ⟨37, 39, 1, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_20 :
    pcp117_odBoxOk 23
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_21 :
    pcp117_odBoxOk 23
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_22 :
    pcp117_odBoxOk 23
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_23 :
    pcp117_odBoxOk 23
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od23_s0_24 :
    pcp117_odBoxOk 23
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp117_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 7, 0, true⟩, ⟨49, 50, 2, 24, 7, 1, false⟩, ⟨50, 51, 2, 23, 5, 1, false⟩,
   ⟨51, 52, 2, 23, 5, 1, false⟩, ⟨52, 53, 2, 22, 6, 1, false⟩, ⟨53, 54, 2, 22, 6, 1, false⟩,
   ⟨54, 55, 2, 21, 6, 1, false⟩, ⟨55, 56, 2, 21, 6, 1, false⟩, ⟨56, 57, 2, 20, 5, 1, false⟩,
   ⟨57, 58, 2, 20, 5, 1, false⟩, ⟨58, 59, 2, 19, 5, 1, false⟩, ⟨59, 60, 2, 19, 7, 0, false⟩,
   ⟨30, 31, 1, 18, 7, 1, false⟩, ⟨31, 32, 1, 17, 6, 1, false⟩, ⟨32, 33, 1, 16, 6, 0, false⟩,
   ⟨33, 34, 1, 15, 5, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 39, 1, 11, 7, 1, false⟩, ⟨39, 41, 1, 9, 6, 0, false⟩,
   ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp117_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp117_pPos pcp117_pNeg pcp117_pPosCol pcp117_pNegCol
      1021 1024 2530 2540 2000 23 48 1 96 2 48 2 pcp117_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od23_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp117_od23_s0 :
    OnRect 1021 1024 2530 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp117_alpha 48 1 23
        48 2 96 2) :=
  pcp117_oddSeg 23 48 2 (by decide) 96 2 (by decide)
    pcp117_od23_s0_boxes rfl pcp117_od23_s0_ok

theorem pcp117_od24_s0_0 :
    pcp117_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp117_od24_s0_1 :
    pcp117_odBoxOk 24
      ⟨51, 52, 2, 23, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od24_s0_2 :
    pcp117_odBoxOk 24
      ⟨26, 27, 1, 22, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od24_s0_3 :
    pcp117_odBoxOk 24
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od24_s0_4 :
    pcp117_odBoxOk 24
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od24_s0_5 :
    pcp117_odBoxOk 24
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od24_s0_6 :
    pcp117_odBoxOk 24
      ⟨30, 32, 1, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od24_s0_7 :
    pcp117_odBoxOk 24
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od24_s0_8 :
    pcp117_odBoxOk 24
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od24_s0_9 :
    pcp117_odBoxOk 24
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od24_s0_10 :
    pcp117_odBoxOk 24
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od24_s0_11 :
    pcp117_odBoxOk 24
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od24_s0_12 :
    pcp117_odBoxOk 24
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od24_s0_13 :
    pcp117_odBoxOk 24
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od24_s0_14 :
    pcp117_odBoxOk 24
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp117_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 7, 4, true⟩, ⟨51, 52, 2, 23, 8, 0, false⟩, ⟨26, 27, 1, 22, 11, 0, false⟩,
   ⟨27, 28, 1, 21, 6, 0, false⟩, ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 30, 1, 19, 5, 0, false⟩,
   ⟨30, 32, 1, 18, 8, 1, false⟩, ⟨32, 34, 1, 16, 7, 0, false⟩, ⟨34, 36, 1, 14, 6, 0, false⟩,
   ⟨36, 38, 1, 12, 6, 0, false⟩, ⟨38, 40, 1, 10, 5, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp117_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp117_pPos pcp117_pNeg pcp117_pPosCol pcp117_pNegCol
      1021 1024 2530 2540 2000 24 48 1 48 1 50 2 pcp117_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp117_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od24_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp117_od24_s0 :
    OnRect 1021 1024 2530 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp117_alpha 48 1 24
        50 2 48 1) :=
  pcp117_oddSeg 24 50 2 (by decide) 48 1 (by decide)
    pcp117_od24_s0_boxes rfl pcp117_od24_s0_ok

theorem pcp117_od25_s0_0 :
    pcp117_odBoxOk 25
      ⟨52, 53, 2, 22, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_1 :
    pcp117_odBoxOk 25
      ⟨53, 54, 2, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_2 :
    pcp117_odBoxOk 25
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_3 :
    pcp117_odBoxOk 25
      ⟨55, 56, 2, 21, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_4 :
    pcp117_odBoxOk 25
      ⟨56, 57, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_5 :
    pcp117_odBoxOk 25
      ⟨57, 58, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_6 :
    pcp117_odBoxOk 25
      ⟨58, 59, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_7 :
    pcp117_odBoxOk 25
      ⟨59, 60, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_8 :
    pcp117_odBoxOk 25
      ⟨60, 61, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_9 :
    pcp117_odBoxOk 25
      ⟨61, 62, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_10 :
    pcp117_odBoxOk 25
      ⟨62, 63, 2, 17, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_11 :
    pcp117_odBoxOk 25
      ⟨63, 64, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_12 :
    pcp117_odBoxOk 25
      ⟨32, 33, 1, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_13 :
    pcp117_odBoxOk 25
      ⟨33, 34, 1, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_14 :
    pcp117_odBoxOk 25
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_15 :
    pcp117_odBoxOk 25
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_16 :
    pcp117_odBoxOk 25
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_17 :
    pcp117_odBoxOk 25
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_18 :
    pcp117_odBoxOk 25
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_19 :
    pcp117_odBoxOk 25
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_20 :
    pcp117_odBoxOk 25
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_21 :
    pcp117_odBoxOk 25
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_22 :
    pcp117_odBoxOk 25
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od25_s0_23 :
    pcp117_odBoxOk 25
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp117_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 6, 0, true⟩, ⟨53, 54, 2, 22, 7, 1, false⟩, ⟨54, 55, 2, 21, 6, 0, false⟩,
   ⟨55, 56, 2, 21, 8, 0, false⟩, ⟨56, 57, 2, 20, 5, 1, false⟩, ⟨57, 58, 2, 20, 5, 1, false⟩,
   ⟨58, 59, 2, 19, 5, 1, false⟩, ⟨59, 60, 2, 19, 5, 1, false⟩, ⟨60, 61, 2, 18, 5, 1, false⟩,
   ⟨61, 62, 2, 18, 5, 1, false⟩, ⟨62, 63, 2, 17, 5, 1, false⟩, ⟨63, 64, 2, 17, 7, 0, false⟩,
   ⟨32, 33, 1, 16, 7, 1, false⟩, ⟨33, 34, 1, 15, 6, 1, false⟩, ⟨34, 35, 1, 14, 6, 0, false⟩,
   ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 38, 1, 11, 5, 0, false⟩,
   ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 41, 1, 9, 7, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp117_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp117_pPos pcp117_pNeg pcp117_pPosCol pcp117_pNegCol
      1021 1024 2530 2540 2000 25 48 1 96 2 52 2 pcp117_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od25_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp117_od25_s0 :
    OnRect 1021 1024 2530 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp117_alpha 48 1 25
        52 2 96 2) :=
  pcp117_oddSeg 25 52 2 (by decide) 96 2 (by decide)
    pcp117_od25_s0_boxes rfl pcp117_od25_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
