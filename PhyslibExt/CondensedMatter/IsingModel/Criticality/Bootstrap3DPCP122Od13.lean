/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP122Core

/-!
# Parent Odd Continuum Chunk 13 for `[64/125,1027/2000]x[1071/800,537/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp122_od20_s0_0 :
    pcp122_odBoxOk 20
      ⟨42, 43, 2, 27, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_1 :
    pcp122_odBoxOk 20
      ⟨43, 44, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_2 :
    pcp122_odBoxOk 20
      ⟨44, 45, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_3 :
    pcp122_odBoxOk 20
      ⟨45, 46, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_4 :
    pcp122_odBoxOk 20
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_5 :
    pcp122_odBoxOk 20
      ⟨47, 49, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_6 :
    pcp122_odBoxOk 20
      ⟨49, 51, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_7 :
    pcp122_odBoxOk 20
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_8 :
    pcp122_odBoxOk 20
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_9 :
    pcp122_odBoxOk 20
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_10 :
    pcp122_odBoxOk 20
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_11 :
    pcp122_odBoxOk 20
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_12 :
    pcp122_odBoxOk 20
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_13 :
    pcp122_odBoxOk 20
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_14 :
    pcp122_odBoxOk 20
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_15 :
    pcp122_odBoxOk 20
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_16 :
    pcp122_odBoxOk 20
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_17 :
    pcp122_odBoxOk 20
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_18 :
    pcp122_odBoxOk 20
      ⟨73, 77, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_19 :
    pcp122_odBoxOk 20
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_20 :
    pcp122_odBoxOk 20
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_21 :
    pcp122_odBoxOk 20
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_22 :
    pcp122_odBoxOk 20
      ⟨178, 185, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od20_s0_23 :
    pcp122_odBoxOk 20
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp122_od20_s0_boxes : List OddFastBox :=
  [⟨42, 43, 2, 27, 7, 4, true⟩, ⟨43, 44, 2, 27, 8, 1, false⟩, ⟨44, 45, 2, 26, 5, 1, false⟩,
   ⟨45, 46, 2, 26, 7, 0, false⟩, ⟨46, 47, 2, 25, 5, 0, false⟩, ⟨47, 49, 2, 25, 7, 1, false⟩,
   ⟨49, 51, 2, 24, 6, 1, false⟩, ⟨51, 53, 2, 23, 6, 0, false⟩, ⟨53, 55, 2, 22, 5, 0, false⟩,
   ⟨55, 57, 2, 21, 5, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩,
   ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 4, 0, false⟩, ⟨71, 73, 2, 13, 4, 0, false⟩,
   ⟨73, 77, 2, 12, 6, 1, false⟩, ⟨77, 81, 2, 10, 6, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩,
   ⟨85, 89, 2, 6, 5, 0, false⟩, ⟨178, 185, 4, 4, 3, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp122_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 20 48 1 192 4 42 2 pcp122_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od20_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od20_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 20
        42 2 192 4) :=
  pcp122_oddSeg 20 42 2 (by decide) 192 4 (by decide)
    pcp122_od20_s0_boxes rfl pcp122_od20_s0_ok

theorem pcp122_od21_s0_0 :
    pcp122_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_1 :
    pcp122_odBoxOk 21
      ⟨90, 91, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_2 :
    pcp122_odBoxOk 21
      ⟨91, 93, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_3 :
    pcp122_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_4 :
    pcp122_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_5 :
    pcp122_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_6 :
    pcp122_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_7 :
    pcp122_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_8 :
    pcp122_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_9 :
    pcp122_odBoxOk 21
      ⟨105, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_10 :
    pcp122_odBoxOk 21
      ⟨109, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_11 :
    pcp122_odBoxOk 21
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_12 :
    pcp122_odBoxOk 21
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_13 :
    pcp122_odBoxOk 21
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_14 :
    pcp122_odBoxOk 21
      ⟨125, 133, 4, 17, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_15 :
    pcp122_odBoxOk 21
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_16 :
    pcp122_odBoxOk 21
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_17 :
    pcp122_odBoxOk 21
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_18 :
    pcp122_odBoxOk 21
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_19 :
    pcp122_odBoxOk 21
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_20 :
    pcp122_odBoxOk 21
      ⟨173, 189, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od21_s0_21 :
    pcp122_odBoxOk 21
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp122_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 8, 0, true⟩, ⟨90, 91, 4, 26, 5, 1, false⟩, ⟨91, 93, 4, 26, 6, 1, false⟩,
   ⟨93, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 6, 1, false⟩, ⟨97, 99, 4, 24, 6, 1, false⟩,
   ⟨99, 101, 4, 24, 6, 1, false⟩, ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩,
   ⟨105, 109, 4, 22, 7, 1, false⟩, ⟨109, 113, 4, 21, 6, 1, false⟩, ⟨113, 117, 4, 20, 6, 0, false⟩,
   ⟨117, 121, 4, 19, 6, 0, false⟩, ⟨121, 125, 4, 18, 6, 0, false⟩, ⟨125, 133, 4, 17, 8, 0, false⟩,
   ⟨133, 141, 4, 15, 6, 0, false⟩, ⟨141, 149, 4, 13, 6, 0, false⟩, ⟨149, 157, 4, 11, 5, 0, false⟩,
   ⟨157, 165, 4, 9, 5, 0, false⟩, ⟨165, 173, 4, 7, 4, 0, false⟩, ⟨173, 189, 4, 5, 5, 0, false⟩,
   ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp122_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 21 48 1 192 4 44 2 pcp122_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od21_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od21_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 21
        44 2 192 4) :=
  pcp122_oddSeg 21 44 2 (by decide) 192 4 (by decide)
    pcp122_od21_s0_boxes rfl pcp122_od21_s0_ok

theorem pcp122_od22_s0_0 :
    pcp122_odBoxOk 22
      ⟨46, 47, 2, 25, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp122_od22_s0_1 :
    pcp122_odBoxOk 22
      ⟨47, 48, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od22_s0_2 :
    pcp122_odBoxOk 22
      ⟨48, 49, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od22_s0_3 :
    pcp122_odBoxOk 22
      ⟨49, 51, 2, 24, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od22_s0_4 :
    pcp122_odBoxOk 22
      ⟨51, 53, 2, 23, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od22_s0_5 :
    pcp122_odBoxOk 22
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od22_s0_6 :
    pcp122_odBoxOk 22
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od22_s0_7 :
    pcp122_odBoxOk 22
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od22_s0_8 :
    pcp122_odBoxOk 22
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od22_s0_9 :
    pcp122_odBoxOk 22
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od22_s0_10 :
    pcp122_odBoxOk 22
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od22_s0_11 :
    pcp122_odBoxOk 22
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od22_s0_12 :
    pcp122_odBoxOk 22
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od22_s0_13 :
    pcp122_odBoxOk 22
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od22_s0_14 :
    pcp122_odBoxOk 22
      ⟨71, 75, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od22_s0_15 :
    pcp122_odBoxOk 22
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od22_s0_16 :
    pcp122_odBoxOk 22
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od22_s0_17 :
    pcp122_odBoxOk 22
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od22_s0_18 :
    pcp122_odBoxOk 22
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od22_s0_19 :
    pcp122_odBoxOk 22
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp122_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 7, 4, true⟩, ⟨47, 48, 2, 25, 7, 1, false⟩, ⟨48, 49, 2, 24, 7, 0, false⟩,
   ⟨49, 51, 2, 24, 9, 1, false⟩, ⟨51, 53, 2, 23, 8, 0, false⟩, ⟨53, 55, 2, 22, 6, 0, false⟩,
   ⟨55, 57, 2, 21, 5, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩,
   ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 75, 2, 13, 7, 1, false⟩,
   ⟨75, 79, 2, 11, 6, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩,
   ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp122_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 22 48 1 96 2 46 2 pcp122_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od22_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od22_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 22
        46 2 96 2) :=
  pcp122_oddSeg 22 46 2 (by decide) 96 2 (by decide)
    pcp122_od22_s0_boxes rfl pcp122_od22_s0_ok

theorem pcp122_od23_s0_0 :
    pcp122_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od23_s0_1 :
    pcp122_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od23_s0_2 :
    pcp122_odBoxOk 23
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od23_s0_3 :
    pcp122_odBoxOk 23
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od23_s0_4 :
    pcp122_odBoxOk 23
      ⟨103, 105, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od23_s0_5 :
    pcp122_odBoxOk 23
      ⟨105, 109, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od23_s0_6 :
    pcp122_odBoxOk 23
      ⟨109, 113, 4, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od23_s0_7 :
    pcp122_odBoxOk 23
      ⟨113, 117, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od23_s0_8 :
    pcp122_odBoxOk 23
      ⟨117, 121, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od23_s0_9 :
    pcp122_odBoxOk 23
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od23_s0_10 :
    pcp122_odBoxOk 23
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od23_s0_11 :
    pcp122_odBoxOk 23
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od23_s0_12 :
    pcp122_odBoxOk 23
      ⟨133, 141, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od23_s0_13 :
    pcp122_odBoxOk 23
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od23_s0_14 :
    pcp122_odBoxOk 23
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od23_s0_15 :
    pcp122_odBoxOk 23
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od23_s0_16 :
    pcp122_odBoxOk 23
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od23_s0_17 :
    pcp122_odBoxOk 23
      ⟨173, 189, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od23_s0_18 :
    pcp122_odBoxOk 23
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp122_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 7, 0, true⟩, ⟨98, 99, 4, 24, 6, 0, false⟩, ⟨99, 101, 4, 24, 6, 1, false⟩,
   ⟨101, 103, 4, 23, 7, 0, false⟩, ⟨103, 105, 4, 23, 8, 0, false⟩, ⟨105, 109, 4, 22, 8, 1, false⟩,
   ⟨109, 113, 4, 21, 8, 1, false⟩, ⟨113, 117, 4, 20, 7, 1, false⟩, ⟨117, 121, 4, 19, 8, 0, false⟩,
   ⟨121, 125, 4, 18, 6, 0, false⟩, ⟨125, 129, 4, 17, 6, 0, false⟩, ⟨129, 133, 4, 16, 6, 0, false⟩,
   ⟨133, 141, 4, 15, 8, 0, false⟩, ⟨141, 149, 4, 13, 6, 0, false⟩, ⟨149, 157, 4, 11, 6, 0, false⟩,
   ⟨157, 165, 4, 9, 5, 0, false⟩, ⟨165, 173, 4, 7, 5, 0, false⟩, ⟨173, 189, 4, 5, 5, 0, false⟩,
   ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp122_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 23 48 1 192 4 48 2 pcp122_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od23_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od23_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 23
        48 2 192 4) :=
  pcp122_oddSeg 23 48 2 (by decide) 192 4 (by decide)
    pcp122_od23_s0_boxes rfl pcp122_od23_s0_ok

theorem pcp122_od24_s0_0 :
    pcp122_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp122_od24_s0_1 :
    pcp122_odBoxOk 24
      ⟨51, 52, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od24_s0_2 :
    pcp122_odBoxOk 24
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od24_s0_3 :
    pcp122_odBoxOk 24
      ⟨53, 55, 2, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od24_s0_4 :
    pcp122_odBoxOk 24
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od24_s0_5 :
    pcp122_odBoxOk 24
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od24_s0_6 :
    pcp122_odBoxOk 24
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od24_s0_7 :
    pcp122_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od24_s0_8 :
    pcp122_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od24_s0_9 :
    pcp122_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od24_s0_10 :
    pcp122_odBoxOk 24
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od24_s0_11 :
    pcp122_odBoxOk 24
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od24_s0_12 :
    pcp122_odBoxOk 24
      ⟨71, 75, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od24_s0_13 :
    pcp122_odBoxOk 24
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od24_s0_14 :
    pcp122_odBoxOk 24
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od24_s0_15 :
    pcp122_odBoxOk 24
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od24_s0_16 :
    pcp122_odBoxOk 24
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od24_s0_17 :
    pcp122_odBoxOk 24
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp122_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 7, 4, true⟩, ⟨51, 52, 2, 23, 7, 1, false⟩, ⟨52, 53, 2, 22, 5, 0, false⟩,
   ⟨53, 55, 2, 22, 7, 1, false⟩, ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩,
   ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩,
   ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩,
   ⟨71, 75, 2, 13, 7, 1, false⟩, ⟨75, 79, 2, 11, 6, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩,
   ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp122_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 24 48 1 96 2 50 2 pcp122_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od24_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od24_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 24
        50 2 96 2) :=
  pcp122_oddSeg 24 50 2 (by decide) 96 2 (by decide)
    pcp122_od24_s0_boxes rfl pcp122_od24_s0_ok

theorem pcp122_od25_s0_0 :
    pcp122_odBoxOk 25
      ⟨52, 53, 2, 22, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od25_s0_1 :
    pcp122_odBoxOk 25
      ⟨106, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od25_s0_2 :
    pcp122_odBoxOk 25
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od25_s0_3 :
    pcp122_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od25_s0_4 :
    pcp122_odBoxOk 25
      ⟨111, 115, 4, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od25_s0_5 :
    pcp122_odBoxOk 25
      ⟨115, 119, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od25_s0_6 :
    pcp122_odBoxOk 25
      ⟨119, 123, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od25_s0_7 :
    pcp122_odBoxOk 25
      ⟨123, 127, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od25_s0_8 :
    pcp122_odBoxOk 25
      ⟨127, 131, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od25_s0_9 :
    pcp122_odBoxOk 25
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od25_s0_10 :
    pcp122_odBoxOk 25
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od25_s0_11 :
    pcp122_odBoxOk 25
      ⟨139, 147, 4, 14, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od25_s0_12 :
    pcp122_odBoxOk 25
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od25_s0_13 :
    pcp122_odBoxOk 25
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od25_s0_14 :
    pcp122_odBoxOk 25
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od25_s0_15 :
    pcp122_odBoxOk 25
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od25_s0_16 :
    pcp122_odBoxOk 25
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp122_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 6, 0, true⟩, ⟨106, 107, 4, 22, 5, 0, false⟩, ⟨107, 109, 4, 22, 6, 1, false⟩,
   ⟨109, 111, 4, 21, 6, 0, false⟩, ⟨111, 115, 4, 21, 8, 1, false⟩, ⟨115, 119, 4, 20, 7, 1, false⟩,
   ⟨119, 123, 4, 19, 7, 1, false⟩, ⟨123, 127, 4, 18, 6, 1, false⟩, ⟨127, 131, 4, 17, 7, 0, false⟩,
   ⟨131, 135, 4, 16, 6, 0, false⟩, ⟨135, 139, 4, 15, 6, 0, false⟩, ⟨139, 147, 4, 14, 9, 0, false⟩,
   ⟨147, 155, 4, 12, 6, 0, false⟩, ⟨155, 163, 4, 10, 6, 0, false⟩, ⟨163, 171, 4, 8, 5, 0, false⟩,
   ⟨171, 179, 4, 6, 5, 0, false⟩, ⟨179, 192, 4, 4, 4, 0, false⟩]
theorem pcp122_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 25 48 1 192 4 52 2 pcp122_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od25_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od25_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 25
        52 2 192 4) :=
  pcp122_oddSeg 25 52 2 (by decide) 192 4 (by decide)
    pcp122_od25_s0_boxes rfl pcp122_od25_s0_ok

theorem pcp122_od26_s0_0 :
    pcp122_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp122_od26_s0_1 :
    pcp122_odBoxOk 26
      ⟨55, 56, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od26_s0_2 :
    pcp122_odBoxOk 26
      ⟨28, 29, 1, 20, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od26_s0_3 :
    pcp122_odBoxOk 26
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od26_s0_4 :
    pcp122_odBoxOk 26
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od26_s0_5 :
    pcp122_odBoxOk 26
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od26_s0_6 :
    pcp122_odBoxOk 26
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od26_s0_7 :
    pcp122_odBoxOk 26
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od26_s0_8 :
    pcp122_odBoxOk 26
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od26_s0_9 :
    pcp122_odBoxOk 26
      ⟨35, 37, 1, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od26_s0_10 :
    pcp122_odBoxOk 26
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od26_s0_11 :
    pcp122_odBoxOk 26
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od26_s0_12 :
    pcp122_odBoxOk 26
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od26_s0_13 :
    pcp122_odBoxOk 26
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od26_s0_14 :
    pcp122_odBoxOk 26
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od26_s0_15 :
    pcp122_odBoxOk 26
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp122_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 7, 3, true⟩, ⟨55, 56, 2, 21, 6, 1, false⟩, ⟨28, 29, 1, 20, 9, 1, false⟩,
   ⟨29, 30, 1, 19, 6, 0, false⟩, ⟨30, 31, 1, 18, 5, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩,
   ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩,
   ⟨35, 37, 1, 13, 7, 1, false⟩, ⟨37, 39, 1, 11, 6, 0, false⟩, ⟨39, 41, 1, 9, 6, 0, false⟩,
   ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp122_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 26 48 1 96 2 54 2 pcp122_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od26_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od26_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 26
        54 2 96 2) :=
  pcp122_oddSeg 26 54 2 (by decide) 96 2 (by decide)
    pcp122_od26_s0_boxes rfl pcp122_od26_s0_ok

theorem pcp122_od27_s0_0 :
    pcp122_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od27_s0_1 :
    pcp122_odBoxOk 27
      ⟨114, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od27_s0_2 :
    pcp122_odBoxOk 27
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od27_s0_3 :
    pcp122_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od27_s0_4 :
    pcp122_odBoxOk 27
      ⟨119, 123, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od27_s0_5 :
    pcp122_odBoxOk 27
      ⟨123, 127, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od27_s0_6 :
    pcp122_odBoxOk 27
      ⟨127, 131, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od27_s0_7 :
    pcp122_odBoxOk 27
      ⟨131, 135, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od27_s0_8 :
    pcp122_odBoxOk 27
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od27_s0_9 :
    pcp122_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od27_s0_10 :
    pcp122_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od27_s0_11 :
    pcp122_odBoxOk 27
      ⟨147, 155, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od27_s0_12 :
    pcp122_odBoxOk 27
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od27_s0_13 :
    pcp122_odBoxOk 27
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od27_s0_14 :
    pcp122_odBoxOk 27
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od27_s0_15 :
    pcp122_odBoxOk 27
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp122_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 6, 0, true⟩, ⟨114, 115, 4, 20, 5, 0, false⟩, ⟨115, 117, 4, 20, 6, 0, false⟩,
   ⟨117, 119, 4, 19, 6, 0, false⟩, ⟨119, 123, 4, 19, 7, 1, false⟩, ⟨123, 127, 4, 18, 7, 1, false⟩,
   ⟨127, 131, 4, 17, 6, 1, false⟩, ⟨131, 135, 4, 16, 8, 0, false⟩, ⟨135, 139, 4, 15, 6, 0, false⟩,
   ⟨139, 143, 4, 14, 6, 0, false⟩, ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 155, 4, 12, 8, 0, false⟩,
   ⟨155, 163, 4, 10, 6, 0, false⟩, ⟨163, 171, 4, 8, 6, 0, false⟩, ⟨171, 179, 4, 6, 5, 0, false⟩,
   ⟨179, 192, 4, 4, 4, 0, false⟩]
theorem pcp122_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 27 48 1 192 4 56 2 pcp122_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od27_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od27_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 27
        56 2 192 4) :=
  pcp122_oddSeg 27 56 2 (by decide) 192 4 (by decide)
    pcp122_od27_s0_boxes rfl pcp122_od27_s0_ok

theorem pcp122_od28_s0_0 :
    pcp122_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp122_od28_s0_1 :
    pcp122_odBoxOk 28
      ⟨59, 60, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od28_s0_2 :
    pcp122_odBoxOk 28
      ⟨30, 31, 1, 18, 14, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od28_s0_3 :
    pcp122_odBoxOk 28
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od28_s0_4 :
    pcp122_odBoxOk 28
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od28_s0_5 :
    pcp122_odBoxOk 28
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od28_s0_6 :
    pcp122_odBoxOk 28
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od28_s0_7 :
    pcp122_odBoxOk 28
      ⟨35, 37, 1, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od28_s0_8 :
    pcp122_odBoxOk 28
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od28_s0_9 :
    pcp122_odBoxOk 28
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od28_s0_10 :
    pcp122_odBoxOk 28
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od28_s0_11 :
    pcp122_odBoxOk 28
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od28_s0_12 :
    pcp122_odBoxOk 28
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od28_s0_13 :
    pcp122_odBoxOk 28
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp122_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 7, 3, true⟩, ⟨59, 60, 2, 19, 7, 0, false⟩, ⟨30, 31, 1, 18, 14, 0, false⟩,
   ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 37, 1, 13, 8, 1, false⟩, ⟨37, 39, 1, 11, 6, 0, false⟩,
   ⟨39, 41, 1, 9, 6, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp122_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 28 48 1 96 2 58 2 pcp122_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od28_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od28_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 28
        58 2 96 2) :=
  pcp122_oddSeg 28 58 2 (by decide) 96 2 (by decide)
    pcp122_od28_s0_boxes rfl pcp122_od28_s0_ok

theorem pcp122_od29_s0_0 :
    pcp122_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od29_s0_1 :
    pcp122_odBoxOk 29
      ⟨122, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od29_s0_2 :
    pcp122_odBoxOk 29
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od29_s0_3 :
    pcp122_odBoxOk 29
      ⟨125, 129, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od29_s0_4 :
    pcp122_odBoxOk 29
      ⟨129, 133, 4, 16, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od29_s0_5 :
    pcp122_odBoxOk 29
      ⟨133, 137, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od29_s0_6 :
    pcp122_odBoxOk 29
      ⟨137, 141, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od29_s0_7 :
    pcp122_odBoxOk 29
      ⟨141, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od29_s0_8 :
    pcp122_odBoxOk 29
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od29_s0_9 :
    pcp122_odBoxOk 29
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od29_s0_10 :
    pcp122_odBoxOk 29
      ⟨153, 161, 4, 10, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od29_s0_11 :
    pcp122_odBoxOk 29
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od29_s0_12 :
    pcp122_odBoxOk 29
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od29_s0_13 :
    pcp122_odBoxOk 29
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od29_s0_14 :
    pcp122_odBoxOk 29
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp122_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 6, 0, true⟩, ⟨122, 123, 4, 18, 5, 0, false⟩, ⟨123, 125, 4, 18, 6, 0, false⟩,
   ⟨125, 129, 4, 17, 8, 1, false⟩, ⟨129, 133, 4, 16, 9, 0, false⟩, ⟨133, 137, 4, 15, 8, 0, false⟩,
   ⟨137, 141, 4, 14, 8, 0, false⟩, ⟨141, 145, 4, 13, 7, 0, false⟩, ⟨145, 149, 4, 12, 6, 0, false⟩,
   ⟨149, 153, 4, 11, 6, 0, false⟩, ⟨153, 161, 4, 10, 8, 1, false⟩, ⟨161, 169, 4, 8, 6, 0, false⟩,
   ⟨169, 177, 4, 6, 6, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩, ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp122_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 29 48 1 384 8 60 2 pcp122_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od29_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od29_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 29
        60 2 384 8) :=
  pcp122_oddSeg 29 60 2 (by decide) 384 8 (by decide)
    pcp122_od29_s0_boxes rfl pcp122_od29_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
