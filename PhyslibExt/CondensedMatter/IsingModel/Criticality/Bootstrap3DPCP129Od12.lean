/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP129Core

/-!
# Parent Odd Continuum Chunk 12 for `[64/125,2051/4000]x[103/80,1031/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp129_od17_s0_0 :
    pcp129_odBoxOk 17
      ⟨36, 37, 2, 30, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_1 :
    pcp129_odBoxOk 17
      ⟨37, 38, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_2 :
    pcp129_odBoxOk 17
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_3 :
    pcp129_odBoxOk 17
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_4 :
    pcp129_odBoxOk 17
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_5 :
    pcp129_odBoxOk 17
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_6 :
    pcp129_odBoxOk 17
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_7 :
    pcp129_odBoxOk 17
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_8 :
    pcp129_odBoxOk 17
      ⟨22, 23, 1, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_9 :
    pcp129_odBoxOk 17
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_10 :
    pcp129_odBoxOk 17
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_11 :
    pcp129_odBoxOk 17
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_12 :
    pcp129_odBoxOk 17
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_13 :
    pcp129_odBoxOk 17
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_14 :
    pcp129_odBoxOk 17
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_15 :
    pcp129_odBoxOk 17
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_16 :
    pcp129_odBoxOk 17
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_17 :
    pcp129_odBoxOk 17
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_18 :
    pcp129_odBoxOk 17
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_19 :
    pcp129_odBoxOk 17
      ⟨33, 35, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_20 :
    pcp129_odBoxOk 17
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_21 :
    pcp129_odBoxOk 17
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_22 :
    pcp129_odBoxOk 17
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_23 :
    pcp129_odBoxOk 17
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_24 :
    pcp129_odBoxOk 17
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od17_s0_25 :
    pcp129_odBoxOk 17
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp129_od17_s0_boxes : List OddFastBox :=
  [⟨36, 37, 2, 30, 8, 3, true⟩, ⟨37, 38, 2, 30, 8, 1, false⟩, ⟨38, 39, 2, 29, 6, 0, false⟩,
   ⟨39, 40, 2, 29, 6, 0, false⟩, ⟨40, 41, 2, 28, 5, 0, false⟩, ⟨41, 42, 2, 28, 5, 0, false⟩,
   ⟨42, 43, 2, 27, 5, 0, false⟩, ⟨43, 44, 2, 27, 5, 0, false⟩, ⟨22, 23, 1, 26, 8, 1, false⟩,
   ⟨23, 24, 1, 25, 6, 0, false⟩, ⟨24, 25, 1, 24, 6, 0, false⟩, ⟨25, 26, 1, 23, 5, 0, false⟩,
   ⟨26, 27, 1, 22, 5, 0, false⟩, ⟨27, 28, 1, 21, 5, 0, false⟩, ⟨28, 29, 1, 20, 5, 0, false⟩,
   ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 31, 1, 18, 4, 0, false⟩, ⟨31, 32, 1, 17, 4, 0, false⟩,
   ⟨32, 33, 1, 16, 4, 0, false⟩, ⟨33, 35, 1, 15, 7, 0, false⟩, ⟨35, 37, 1, 13, 6, 0, false⟩,
   ⟨37, 39, 1, 11, 5, 0, false⟩, ⟨39, 41, 1, 9, 5, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩,
   ⟨43, 45, 1, 5, 4, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp129_od17_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 17 48 1 48 1 36 2 pcp129_od17_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od17_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od17_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 17
        36 2 48 1) :=
  pcp129_oddSeg 17 36 2 (by decide) 48 1 (by decide)
    pcp129_od17_s0_boxes rfl pcp129_od17_s0_ok

theorem pcp129_od18_s0_0 :
    pcp129_odBoxOk 18
      ⟨38, 39, 2, 29, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_1 :
    pcp129_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_2 :
    pcp129_odBoxOk 18
      ⟨79, 81, 4, 29, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_3 :
    pcp129_odBoxOk 18
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_4 :
    pcp129_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_5 :
    pcp129_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_6 :
    pcp129_odBoxOk 18
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_7 :
    pcp129_odBoxOk 18
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_8 :
    pcp129_odBoxOk 18
      ⟨91, 95, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_9 :
    pcp129_odBoxOk 18
      ⟨95, 99, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_10 :
    pcp129_odBoxOk 18
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_11 :
    pcp129_odBoxOk 18
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_12 :
    pcp129_odBoxOk 18
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_13 :
    pcp129_odBoxOk 18
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_14 :
    pcp129_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_15 :
    pcp129_odBoxOk 18
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_16 :
    pcp129_odBoxOk 18
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_17 :
    pcp129_odBoxOk 18
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_18 :
    pcp129_odBoxOk 18
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_19 :
    pcp129_odBoxOk 18
      ⟨135, 143, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_20 :
    pcp129_odBoxOk 18
      ⟨143, 151, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_21 :
    pcp129_odBoxOk 18
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_22 :
    pcp129_odBoxOk 18
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_23 :
    pcp129_odBoxOk 18
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_24 :
    pcp129_odBoxOk 18
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od18_s0_25 :
    pcp129_odBoxOk 18
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp129_od18_s0_boxes : List OddFastBox :=
  [⟨38, 39, 2, 29, 10, 1, true⟩, ⟨78, 79, 4, 29, 6, 0, false⟩, ⟨79, 81, 4, 29, 8, 0, false⟩,
   ⟨81, 83, 4, 28, 6, 0, false⟩, ⟨83, 85, 4, 28, 6, 0, false⟩, ⟨85, 87, 4, 27, 6, 0, false⟩,
   ⟨87, 89, 4, 27, 5, 0, false⟩, ⟨89, 91, 4, 26, 5, 0, false⟩, ⟨91, 95, 4, 26, 7, 1, false⟩,
   ⟨95, 99, 4, 25, 7, 0, false⟩, ⟨99, 103, 4, 24, 6, 0, false⟩, ⟨103, 107, 4, 23, 6, 0, false⟩,
   ⟨107, 111, 4, 22, 5, 0, false⟩, ⟨111, 115, 4, 21, 5, 0, false⟩, ⟨115, 119, 4, 20, 5, 0, false⟩,
   ⟨119, 123, 4, 19, 5, 0, false⟩, ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩,
   ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 143, 4, 15, 7, 0, false⟩, ⟨143, 151, 4, 13, 6, 0, false⟩,
   ⟨151, 159, 4, 11, 5, 0, false⟩, ⟨159, 167, 4, 9, 5, 0, false⟩, ⟨167, 175, 4, 7, 5, 0, false⟩,
   ⟨175, 183, 4, 5, 4, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp129_od18_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 18 48 1 192 4 38 2 pcp129_od18_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od18_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od18_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 18
        38 2 192 4) :=
  pcp129_oddSeg 18 38 2 (by decide) 192 4 (by decide)
    pcp129_od18_s0_boxes rfl pcp129_od18_s0_ok

theorem pcp129_od19_s0_0 :
    pcp129_odBoxOk 19
      ⟨40, 41, 2, 28, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_1 :
    pcp129_odBoxOk 19
      ⟨41, 42, 2, 28, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_2 :
    pcp129_odBoxOk 19
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_3 :
    pcp129_odBoxOk 19
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_4 :
    pcp129_odBoxOk 19
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_5 :
    pcp129_odBoxOk 19
      ⟨45, 47, 2, 26, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_6 :
    pcp129_odBoxOk 19
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_7 :
    pcp129_odBoxOk 19
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_8 :
    pcp129_odBoxOk 19
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_9 :
    pcp129_odBoxOk 19
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_10 :
    pcp129_odBoxOk 19
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_11 :
    pcp129_odBoxOk 19
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_12 :
    pcp129_odBoxOk 19
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_13 :
    pcp129_odBoxOk 19
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_14 :
    pcp129_odBoxOk 19
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_15 :
    pcp129_odBoxOk 19
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_16 :
    pcp129_odBoxOk 19
      ⟨67, 71, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_17 :
    pcp129_odBoxOk 19
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_18 :
    pcp129_odBoxOk 19
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_19 :
    pcp129_odBoxOk 19
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_20 :
    pcp129_odBoxOk 19
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_21 :
    pcp129_odBoxOk 19
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od19_s0_22 :
    pcp129_odBoxOk 19
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp129_od19_s0_boxes : List OddFastBox :=
  [⟨40, 41, 2, 28, 7, 3, true⟩, ⟨41, 42, 2, 28, 8, 0, false⟩, ⟨42, 43, 2, 27, 5, 0, false⟩,
   ⟨43, 44, 2, 27, 5, 0, false⟩, ⟨44, 45, 2, 26, 5, 0, false⟩, ⟨45, 47, 2, 26, 9, 1, false⟩,
   ⟨47, 49, 2, 25, 7, 0, false⟩, ⟨49, 51, 2, 24, 6, 0, false⟩, ⟨51, 53, 2, 23, 6, 0, false⟩,
   ⟨53, 55, 2, 22, 5, 0, false⟩, ⟨55, 57, 2, 21, 5, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩,
   ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 4, 0, false⟩,
   ⟨65, 67, 2, 16, 4, 0, false⟩, ⟨67, 71, 2, 15, 7, 0, false⟩, ⟨71, 75, 2, 13, 6, 0, false⟩,
   ⟨75, 79, 2, 11, 5, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩,
   ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp129_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 19 48 1 96 2 40 2 pcp129_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od19_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od19_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 19
        40 2 96 2) :=
  pcp129_oddSeg 19 40 2 (by decide) 96 2 (by decide)
    pcp129_od19_s0_boxes rfl pcp129_od19_s0_ok

theorem pcp129_od20_s0_0 :
    pcp129_odBoxOk 20
      ⟨42, 43, 2, 27, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_1 :
    pcp129_odBoxOk 20
      ⟨43, 44, 2, 27, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_2 :
    pcp129_odBoxOk 20
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_3 :
    pcp129_odBoxOk 20
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_4 :
    pcp129_odBoxOk 20
      ⟨23, 24, 1, 25, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_5 :
    pcp129_odBoxOk 20
      ⟨24, 25, 1, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_6 :
    pcp129_odBoxOk 20
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_7 :
    pcp129_odBoxOk 20
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_8 :
    pcp129_odBoxOk 20
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_9 :
    pcp129_odBoxOk 20
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_10 :
    pcp129_odBoxOk 20
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_11 :
    pcp129_odBoxOk 20
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_12 :
    pcp129_odBoxOk 20
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_13 :
    pcp129_odBoxOk 20
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_14 :
    pcp129_odBoxOk 20
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_15 :
    pcp129_odBoxOk 20
      ⟨34, 36, 1, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_16 :
    pcp129_odBoxOk 20
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_17 :
    pcp129_odBoxOk 20
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_18 :
    pcp129_odBoxOk 20
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_19 :
    pcp129_odBoxOk 20
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_20 :
    pcp129_odBoxOk 20
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od20_s0_21 :
    pcp129_odBoxOk 20
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od20_s0_boxes : List OddFastBox :=
  [⟨42, 43, 2, 27, 7, 0, true⟩, ⟨43, 44, 2, 27, 9, 1, false⟩, ⟨44, 45, 2, 26, 6, 0, false⟩,
   ⟨45, 46, 2, 26, 5, 0, false⟩, ⟨23, 24, 1, 25, 9, 1, false⟩, ⟨24, 25, 1, 24, 7, 0, false⟩,
   ⟨25, 26, 1, 23, 6, 0, false⟩, ⟨26, 27, 1, 22, 6, 0, false⟩, ⟨27, 28, 1, 21, 6, 0, false⟩,
   ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 31, 1, 18, 5, 0, false⟩,
   ⟨31, 32, 1, 17, 5, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 36, 1, 14, 7, 1, false⟩, ⟨36, 38, 1, 12, 6, 0, false⟩, ⟨38, 40, 1, 10, 5, 0, false⟩,
   ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp129_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 20 48 1 48 1 42 2 pcp129_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od20_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od20_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 20
        42 2 48 1) :=
  pcp129_oddSeg 20 42 2 (by decide) 48 1 (by decide)
    pcp129_od20_s0_boxes rfl pcp129_od20_s0_ok

theorem pcp129_od21_s0_0 :
    pcp129_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od21_s0_1 :
    pcp129_odBoxOk 21
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od21_s0_2 :
    pcp129_odBoxOk 21
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od21_s0_3 :
    pcp129_odBoxOk 21
      ⟨47, 49, 2, 25, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od21_s0_4 :
    pcp129_odBoxOk 21
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od21_s0_5 :
    pcp129_odBoxOk 21
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od21_s0_6 :
    pcp129_odBoxOk 21
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od21_s0_7 :
    pcp129_odBoxOk 21
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od21_s0_8 :
    pcp129_odBoxOk 21
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od21_s0_9 :
    pcp129_odBoxOk 21
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od21_s0_10 :
    pcp129_odBoxOk 21
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od21_s0_11 :
    pcp129_odBoxOk 21
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od21_s0_12 :
    pcp129_odBoxOk 21
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od21_s0_13 :
    pcp129_odBoxOk 21
      ⟨67, 71, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od21_s0_14 :
    pcp129_odBoxOk 21
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od21_s0_15 :
    pcp129_odBoxOk 21
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od21_s0_16 :
    pcp129_odBoxOk 21
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od21_s0_17 :
    pcp129_odBoxOk 21
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od21_s0_18 :
    pcp129_odBoxOk 21
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od21_s0_19 :
    pcp129_odBoxOk 21
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp129_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 8, 0, true⟩, ⟨45, 46, 2, 26, 6, 0, false⟩, ⟨46, 47, 2, 25, 5, 0, false⟩,
   ⟨47, 49, 2, 25, 8, 0, false⟩, ⟨49, 51, 2, 24, 6, 0, false⟩, ⟨51, 53, 2, 23, 6, 0, false⟩,
   ⟨53, 55, 2, 22, 6, 0, false⟩, ⟨55, 57, 2, 21, 5, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩,
   ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩,
   ⟨65, 67, 2, 16, 4, 0, false⟩, ⟨67, 71, 2, 15, 7, 0, false⟩, ⟨71, 75, 2, 13, 6, 0, false⟩,
   ⟨75, 79, 2, 11, 6, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩,
   ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp129_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 21 48 1 96 2 44 2 pcp129_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od21_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od21_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 21
        44 2 96 2) :=
  pcp129_oddSeg 21 44 2 (by decide) 96 2 (by decide)
    pcp129_od21_s0_boxes rfl pcp129_od21_s0_ok

theorem pcp129_od22_s0_0 :
    pcp129_odBoxOk 22
      ⟨46, 47, 2, 25, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od22_s0_1 :
    pcp129_odBoxOk 22
      ⟨47, 48, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od22_s0_2 :
    pcp129_odBoxOk 22
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od22_s0_3 :
    pcp129_odBoxOk 22
      ⟨49, 51, 2, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od22_s0_4 :
    pcp129_odBoxOk 22
      ⟨51, 53, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od22_s0_5 :
    pcp129_odBoxOk 22
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od22_s0_6 :
    pcp129_odBoxOk 22
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od22_s0_7 :
    pcp129_odBoxOk 22
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od22_s0_8 :
    pcp129_odBoxOk 22
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od22_s0_9 :
    pcp129_odBoxOk 22
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od22_s0_10 :
    pcp129_odBoxOk 22
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od22_s0_11 :
    pcp129_odBoxOk 22
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od22_s0_12 :
    pcp129_odBoxOk 22
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od22_s0_13 :
    pcp129_odBoxOk 22
      ⟨69, 73, 2, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od22_s0_14 :
    pcp129_odBoxOk 22
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od22_s0_15 :
    pcp129_odBoxOk 22
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od22_s0_16 :
    pcp129_odBoxOk 22
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od22_s0_17 :
    pcp129_odBoxOk 22
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od22_s0_18 :
    pcp129_odBoxOk 22
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od22_s0_19 :
    pcp129_odBoxOk 22
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 7, 0, true⟩, ⟨47, 48, 2, 25, 8, 1, false⟩, ⟨48, 49, 2, 24, 5, 0, false⟩,
   ⟨49, 51, 2, 24, 8, 1, false⟩, ⟨51, 53, 2, 23, 7, 0, false⟩, ⟨53, 55, 2, 22, 6, 0, false⟩,
   ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩,
   ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 73, 2, 14, 8, 1, false⟩, ⟨73, 77, 2, 12, 6, 0, false⟩,
   ⟨77, 81, 2, 10, 6, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩,
   ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp129_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 22 48 1 192 4 46 2 pcp129_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od22_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od22_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 22
        46 2 192 4) :=
  pcp129_oddSeg 22 46 2 (by decide) 192 4 (by decide)
    pcp129_od22_s0_boxes rfl pcp129_od22_s0_ok

theorem pcp129_od23_s0_0 :
    pcp129_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od23_s0_1 :
    pcp129_odBoxOk 23
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od23_s0_2 :
    pcp129_odBoxOk 23
      ⟨25, 26, 1, 23, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od23_s0_3 :
    pcp129_odBoxOk 23
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od23_s0_4 :
    pcp129_odBoxOk 23
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od23_s0_5 :
    pcp129_odBoxOk 23
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od23_s0_6 :
    pcp129_odBoxOk 23
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od23_s0_7 :
    pcp129_odBoxOk 23
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od23_s0_8 :
    pcp129_odBoxOk 23
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od23_s0_9 :
    pcp129_odBoxOk 23
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od23_s0_10 :
    pcp129_odBoxOk 23
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od23_s0_11 :
    pcp129_odBoxOk 23
      ⟨34, 36, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od23_s0_12 :
    pcp129_odBoxOk 23
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od23_s0_13 :
    pcp129_odBoxOk 23
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od23_s0_14 :
    pcp129_odBoxOk 23
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od23_s0_15 :
    pcp129_odBoxOk 23
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od23_s0_16 :
    pcp129_odBoxOk 23
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od23_s0_17 :
    pcp129_odBoxOk 23
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 7, 0, true⟩, ⟨49, 50, 2, 24, 6, 0, false⟩, ⟨25, 26, 1, 23, 9, 0, false⟩,
   ⟨26, 27, 1, 22, 6, 0, false⟩, ⟨27, 28, 1, 21, 6, 0, false⟩, ⟨28, 29, 1, 20, 6, 0, false⟩,
   ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 31, 1, 18, 5, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩,
   ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩, ⟨34, 36, 1, 14, 7, 0, false⟩,
   ⟨36, 38, 1, 12, 6, 0, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp129_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 23 48 1 48 1 48 2 pcp129_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od23_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od23_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 23
        48 2 48 1) :=
  pcp129_oddSeg 23 48 2 (by decide) 48 1 (by decide)
    pcp129_od23_s0_boxes rfl pcp129_od23_s0_ok

theorem pcp129_od24_s0_0 :
    pcp129_odBoxOk 24
      ⟨50, 51, 2, 23, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od24_s0_1 :
    pcp129_odBoxOk 24
      ⟨51, 52, 2, 23, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od24_s0_2 :
    pcp129_odBoxOk 24
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od24_s0_3 :
    pcp129_odBoxOk 24
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od24_s0_4 :
    pcp129_odBoxOk 24
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od24_s0_5 :
    pcp129_odBoxOk 24
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od24_s0_6 :
    pcp129_odBoxOk 24
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od24_s0_7 :
    pcp129_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od24_s0_8 :
    pcp129_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od24_s0_9 :
    pcp129_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od24_s0_10 :
    pcp129_odBoxOk 24
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od24_s0_11 :
    pcp129_odBoxOk 24
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od24_s0_12 :
    pcp129_odBoxOk 24
      ⟨71, 75, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od24_s0_13 :
    pcp129_odBoxOk 24
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od24_s0_14 :
    pcp129_odBoxOk 24
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od24_s0_15 :
    pcp129_odBoxOk 24
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od24_s0_16 :
    pcp129_odBoxOk 24
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od24_s0_17 :
    pcp129_odBoxOk 24
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp129_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 6, 0, true⟩, ⟨51, 52, 2, 23, 9, 0, false⟩, ⟨52, 53, 2, 22, 5, 0, false⟩,
   ⟨53, 55, 2, 22, 7, 0, false⟩, ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 6, 0, false⟩,
   ⟨59, 61, 2, 19, 6, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩,
   ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩,
   ⟨71, 75, 2, 13, 7, 0, false⟩, ⟨75, 79, 2, 11, 6, 0, false⟩, ⟨79, 83, 2, 9, 6, 0, false⟩,
   ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp129_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 24 48 1 96 2 50 2 pcp129_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od24_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od24_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 24
        50 2 96 2) :=
  pcp129_oddSeg 24 50 2 (by decide) 96 2 (by decide)
    pcp129_od24_s0_boxes rfl pcp129_od24_s0_ok

theorem pcp129_od25_s0_0 :
    pcp129_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od25_s0_1 :
    pcp129_odBoxOk 25
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od25_s0_2 :
    pcp129_odBoxOk 25
      ⟨27, 28, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od25_s0_3 :
    pcp129_odBoxOk 25
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od25_s0_4 :
    pcp129_odBoxOk 25
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od25_s0_5 :
    pcp129_odBoxOk 25
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od25_s0_6 :
    pcp129_odBoxOk 25
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od25_s0_7 :
    pcp129_odBoxOk 25
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od25_s0_8 :
    pcp129_odBoxOk 25
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od25_s0_9 :
    pcp129_odBoxOk 25
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od25_s0_10 :
    pcp129_odBoxOk 25
      ⟨35, 37, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od25_s0_11 :
    pcp129_odBoxOk 25
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od25_s0_12 :
    pcp129_odBoxOk 25
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od25_s0_13 :
    pcp129_odBoxOk 25
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od25_s0_14 :
    pcp129_odBoxOk 25
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od25_s0_15 :
    pcp129_odBoxOk 25
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp129_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 7, 0, true⟩, ⟨53, 54, 2, 22, 6, 0, false⟩, ⟨27, 28, 1, 21, 7, 0, false⟩,
   ⟨28, 29, 1, 20, 6, 0, false⟩, ⟨29, 30, 1, 19, 6, 0, false⟩, ⟨30, 31, 1, 18, 5, 0, false⟩,
   ⟨31, 32, 1, 17, 5, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 37, 1, 13, 7, 0, false⟩, ⟨37, 39, 1, 11, 6, 0, false⟩,
   ⟨39, 41, 1, 9, 5, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 4, 0, false⟩,
   ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp129_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 25 48 1 48 1 52 2 pcp129_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od25_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od25_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 25
        52 2 48 1) :=
  pcp129_oddSeg 25 52 2 (by decide) 48 1 (by decide)
    pcp129_od25_s0_boxes rfl pcp129_od25_s0_ok

theorem pcp129_od26_s0_0 :
    pcp129_odBoxOk 26
      ⟨54, 55, 2, 21, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od26_s0_1 :
    pcp129_odBoxOk 26
      ⟨55, 56, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od26_s0_2 :
    pcp129_odBoxOk 26
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od26_s0_3 :
    pcp129_odBoxOk 26
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od26_s0_4 :
    pcp129_odBoxOk 26
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od26_s0_5 :
    pcp129_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od26_s0_6 :
    pcp129_odBoxOk 26
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od26_s0_7 :
    pcp129_odBoxOk 26
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od26_s0_8 :
    pcp129_odBoxOk 26
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od26_s0_9 :
    pcp129_odBoxOk 26
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od26_s0_10 :
    pcp129_odBoxOk 26
      ⟨71, 75, 2, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od26_s0_11 :
    pcp129_odBoxOk 26
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od26_s0_12 :
    pcp129_odBoxOk 26
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od26_s0_13 :
    pcp129_odBoxOk 26
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od26_s0_14 :
    pcp129_odBoxOk 26
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od26_s0_15 :
    pcp129_odBoxOk 26
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp129_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 6, 0, true⟩, ⟨55, 56, 2, 21, 7, 0, false⟩, ⟨56, 57, 2, 20, 5, 0, false⟩,
   ⟨57, 59, 2, 20, 6, 0, false⟩, ⟨59, 61, 2, 19, 6, 0, false⟩, ⟨61, 63, 2, 18, 6, 0, false⟩,
   ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩,
   ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 75, 2, 13, 8, 0, false⟩, ⟨75, 79, 2, 11, 6, 0, false⟩,
   ⟨79, 83, 2, 9, 6, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩,
   ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp129_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 26 48 1 96 2 54 2 pcp129_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od26_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od26_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 26
        54 2 96 2) :=
  pcp129_oddSeg 26 54 2 (by decide) 96 2 (by decide)
    pcp129_od26_s0_boxes rfl pcp129_od26_s0_ok

theorem pcp129_od27_s0_0 :
    pcp129_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od27_s0_1 :
    pcp129_odBoxOk 27
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od27_s0_2 :
    pcp129_odBoxOk 27
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od27_s0_3 :
    pcp129_odBoxOk 27
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od27_s0_4 :
    pcp129_odBoxOk 27
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od27_s0_5 :
    pcp129_odBoxOk 27
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od27_s0_6 :
    pcp129_odBoxOk 27
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od27_s0_7 :
    pcp129_odBoxOk 27
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od27_s0_8 :
    pcp129_odBoxOk 27
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od27_s0_9 :
    pcp129_odBoxOk 27
      ⟨36, 38, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od27_s0_10 :
    pcp129_odBoxOk 27
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od27_s0_11 :
    pcp129_odBoxOk 27
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od27_s0_12 :
    pcp129_odBoxOk 27
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od27_s0_13 :
    pcp129_odBoxOk 27
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od27_s0_14 :
    pcp129_odBoxOk 27
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 6, 0, true⟩, ⟨57, 58, 2, 20, 5, 0, false⟩, ⟨29, 30, 1, 19, 7, 0, false⟩,
   ⟨30, 31, 1, 18, 6, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩,
   ⟨33, 34, 1, 15, 5, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 38, 1, 12, 7, 0, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp129_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 27 48 1 48 1 56 2 pcp129_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od27_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od27_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 27
        56 2 48 1) :=
  pcp129_oddSeg 27 56 2 (by decide) 48 1 (by decide)
    pcp129_od27_s0_boxes rfl pcp129_od27_s0_ok

theorem pcp129_od28_s0_0 :
    pcp129_odBoxOk 28
      ⟨58, 59, 2, 19, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od28_s0_1 :
    pcp129_odBoxOk 28
      ⟨59, 60, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od28_s0_2 :
    pcp129_odBoxOk 28
      ⟨30, 31, 1, 18, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od28_s0_3 :
    pcp129_odBoxOk 28
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od28_s0_4 :
    pcp129_odBoxOk 28
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od28_s0_5 :
    pcp129_odBoxOk 28
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od28_s0_6 :
    pcp129_odBoxOk 28
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od28_s0_7 :
    pcp129_odBoxOk 28
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od28_s0_8 :
    pcp129_odBoxOk 28
      ⟨36, 38, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od28_s0_9 :
    pcp129_odBoxOk 28
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od28_s0_10 :
    pcp129_odBoxOk 28
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od28_s0_11 :
    pcp129_odBoxOk 28
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od28_s0_12 :
    pcp129_odBoxOk 28
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od28_s0_13 :
    pcp129_odBoxOk 28
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 6, 0, true⟩, ⟨59, 60, 2, 19, 7, 0, false⟩, ⟨30, 31, 1, 18, 8, 0, false⟩,
   ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 33, 1, 16, 6, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 38, 1, 12, 8, 0, false⟩,
   ⟨38, 40, 1, 10, 6, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp129_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 28 48 1 48 1 58 2 pcp129_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od28_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od28_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 28
        58 2 48 1) :=
  pcp129_oddSeg 28 58 2 (by decide) 48 1 (by decide)
    pcp129_od28_s0_boxes rfl pcp129_od28_s0_ok

theorem pcp129_od29_s0_0 :
    pcp129_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od29_s0_1 :
    pcp129_odBoxOk 29
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od29_s0_2 :
    pcp129_odBoxOk 29
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od29_s0_3 :
    pcp129_odBoxOk 29
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od29_s0_4 :
    pcp129_odBoxOk 29
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od29_s0_5 :
    pcp129_odBoxOk 29
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od29_s0_6 :
    pcp129_odBoxOk 29
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od29_s0_7 :
    pcp129_odBoxOk 29
      ⟨36, 38, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od29_s0_8 :
    pcp129_odBoxOk 29
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od29_s0_9 :
    pcp129_odBoxOk 29
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od29_s0_10 :
    pcp129_odBoxOk 29
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od29_s0_11 :
    pcp129_odBoxOk 29
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od29_s0_12 :
    pcp129_odBoxOk 29
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 6, 0, true⟩, ⟨61, 62, 2, 18, 5, 0, false⟩, ⟨31, 32, 1, 17, 6, 0, false⟩,
   ⟨32, 33, 1, 16, 6, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩,
   ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 38, 1, 12, 8, 0, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩,
   ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp129_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 29 48 1 48 1 60 2 pcp129_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od29_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od29_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 29
        60 2 48 1) :=
  pcp129_oddSeg 29 60 2 (by decide) 48 1 (by decide)
    pcp129_od29_s0_boxes rfl pcp129_od29_s0_ok

theorem pcp129_od30_s0_0 :
    pcp129_odBoxOk 30
      ⟨62, 63, 2, 17, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od30_s0_1 :
    pcp129_odBoxOk 30
      ⟨63, 64, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od30_s0_2 :
    pcp129_odBoxOk 30
      ⟨32, 33, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od30_s0_3 :
    pcp129_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od30_s0_4 :
    pcp129_odBoxOk 30
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od30_s0_5 :
    pcp129_odBoxOk 30
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od30_s0_6 :
    pcp129_odBoxOk 30
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od30_s0_7 :
    pcp129_odBoxOk 30
      ⟨37, 39, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od30_s0_8 :
    pcp129_odBoxOk 30
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od30_s0_9 :
    pcp129_odBoxOk 30
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od30_s0_10 :
    pcp129_odBoxOk 30
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od30_s0_11 :
    pcp129_odBoxOk 30
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od30_s0_12 :
    pcp129_odBoxOk 30
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 6, 0, true⟩, ⟨63, 64, 2, 17, 6, 0, false⟩, ⟨32, 33, 1, 16, 8, 0, false⟩,
   ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 39, 1, 11, 7, 0, false⟩, ⟨39, 41, 1, 9, 6, 0, false⟩,
   ⟨41, 43, 1, 7, 6, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp129_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 30 48 1 96 2 62 2 pcp129_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od30_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od30_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od30_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 30
        62 2 96 2) :=
  pcp129_oddSeg 30 62 2 (by decide) 96 2 (by decide)
    pcp129_od30_s0_boxes rfl pcp129_od30_s0_ok

theorem pcp129_od31_s0_0 :
    pcp129_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od31_s0_1 :
    pcp129_odBoxOk 31
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od31_s0_2 :
    pcp129_odBoxOk 31
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od31_s0_3 :
    pcp129_odBoxOk 31
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od31_s0_4 :
    pcp129_odBoxOk 31
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od31_s0_5 :
    pcp129_odBoxOk 31
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od31_s0_6 :
    pcp129_odBoxOk 31
      ⟨37, 39, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od31_s0_7 :
    pcp129_odBoxOk 31
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od31_s0_8 :
    pcp129_odBoxOk 31
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od31_s0_9 :
    pcp129_odBoxOk 31
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od31_s0_10 :
    pcp129_odBoxOk 31
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od31_s0_11 :
    pcp129_odBoxOk 31
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 6, 0, true⟩, ⟨65, 66, 2, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 6, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩,
   ⟨37, 39, 1, 11, 7, 0, false⟩, ⟨39, 41, 1, 9, 6, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp129_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 31 48 1 96 2 64 2 pcp129_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od31_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od31_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 31
        64 2 96 2) :=
  pcp129_oddSeg 31 64 2 (by decide) 96 2 (by decide)
    pcp129_od31_s0_boxes rfl pcp129_od31_s0_ok

theorem pcp129_od32_s0_0 :
    pcp129_odBoxOk 32
      ⟨66, 67, 2, 15, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od32_s0_1 :
    pcp129_odBoxOk 32
      ⟨67, 68, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od32_s0_2 :
    pcp129_odBoxOk 32
      ⟨34, 35, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od32_s0_3 :
    pcp129_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od32_s0_4 :
    pcp129_odBoxOk 32
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od32_s0_5 :
    pcp129_odBoxOk 32
      ⟨37, 39, 1, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od32_s0_6 :
    pcp129_odBoxOk 32
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od32_s0_7 :
    pcp129_odBoxOk 32
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od32_s0_8 :
    pcp129_odBoxOk 32
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od32_s0_9 :
    pcp129_odBoxOk 32
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od32_s0_10 :
    pcp129_odBoxOk 32
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 6, 0, true⟩, ⟨67, 68, 2, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 7, 0, false⟩,
   ⟨35, 36, 1, 13, 6, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 39, 1, 11, 8, 0, false⟩,
   ⟨39, 41, 1, 9, 7, 0, false⟩, ⟨41, 43, 1, 7, 6, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp129_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 32 48 1 96 2 66 2 pcp129_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od32_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od32_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 32
        66 2 96 2) :=
  pcp129_oddSeg 32 66 2 (by decide) 96 2 (by decide)
    pcp129_od32_s0_boxes rfl pcp129_od32_s0_ok

theorem pcp129_od33_s0_0 :
    pcp129_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od33_s0_1 :
    pcp129_odBoxOk 33
      ⟨69, 70, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od33_s0_2 :
    pcp129_odBoxOk 33
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od33_s0_3 :
    pcp129_odBoxOk 33
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od33_s0_4 :
    pcp129_odBoxOk 33
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od33_s0_5 :
    pcp129_odBoxOk 33
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od33_s0_6 :
    pcp129_odBoxOk 33
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od33_s0_7 :
    pcp129_odBoxOk 33
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od33_s0_8 :
    pcp129_odBoxOk 33
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od33_s0_9 :
    pcp129_odBoxOk 33
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 6, 0, true⟩, ⟨69, 70, 2, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 6, 0, false⟩,
   ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 40, 1, 10, 7, 0, false⟩,
   ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp129_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 33 48 1 48 1 68 2 pcp129_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od33_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od33_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 33
        68 2 48 1) :=
  pcp129_oddSeg 33 68 2 (by decide) 48 1 (by decide)
    pcp129_od33_s0_boxes rfl pcp129_od33_s0_ok

theorem pcp129_od34_s0_0 :
    pcp129_odBoxOk 34
      ⟨70, 71, 2, 13, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od34_s0_1 :
    pcp129_odBoxOk 34
      ⟨71, 72, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od34_s0_2 :
    pcp129_odBoxOk 34
      ⟨36, 37, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od34_s0_3 :
    pcp129_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od34_s0_4 :
    pcp129_odBoxOk 34
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od34_s0_5 :
    pcp129_odBoxOk 34
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od34_s0_6 :
    pcp129_odBoxOk 34
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od34_s0_7 :
    pcp129_odBoxOk 34
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od34_s0_8 :
    pcp129_odBoxOk 34
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od34_s0_9 :
    pcp129_odBoxOk 34
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 6, 0, true⟩, ⟨71, 72, 2, 13, 6, 0, false⟩, ⟨36, 37, 1, 12, 7, 0, false⟩,
   ⟨37, 38, 1, 11, 6, 0, false⟩, ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 41, 1, 9, 7, 0, false⟩,
   ⟨41, 43, 1, 7, 6, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp129_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 34 48 1 96 2 70 2 pcp129_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od34_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od34_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od34_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 34
        70 2 96 2) :=
  pcp129_oddSeg 34 70 2 (by decide) 96 2 (by decide)
    pcp129_od34_s0_boxes rfl pcp129_od34_s0_ok

theorem pcp129_od35_s0_0 :
    pcp129_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od35_s0_1 :
    pcp129_odBoxOk 35
      ⟨73, 74, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od35_s0_2 :
    pcp129_odBoxOk 35
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od35_s0_3 :
    pcp129_odBoxOk 35
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od35_s0_4 :
    pcp129_odBoxOk 35
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od35_s0_5 :
    pcp129_odBoxOk 35
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od35_s0_6 :
    pcp129_odBoxOk 35
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od35_s0_7 :
    pcp129_odBoxOk 35
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od35_s0_8 :
    pcp129_odBoxOk 35
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 6, 0, true⟩, ⟨73, 74, 2, 12, 5, 0, false⟩, ⟨37, 38, 1, 11, 6, 0, false⟩,
   ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 41, 1, 9, 7, 0, false⟩, ⟨41, 43, 1, 7, 6, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp129_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 35 48 1 96 2 72 2 pcp129_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od35_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od35_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 35
        72 2 96 2) :=
  pcp129_oddSeg 35 72 2 (by decide) 96 2 (by decide)
    pcp129_od35_s0_boxes rfl pcp129_od35_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
