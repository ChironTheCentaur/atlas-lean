/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP013Core

/-!
# Parent Odd Continuum Chunk 12 for `[103/200,517/1000]x[34/25,1093/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp013_od13_s0_0 :
    pcp013_odBoxOk 13
      ⟨56, 57, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_1 :
    pcp013_odBoxOk 13
      ⟨57, 58, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_2 :
    pcp013_odBoxOk 13
      ⟨58, 59, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_3 :
    pcp013_odBoxOk 13
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_4 :
    pcp013_odBoxOk 13
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_5 :
    pcp013_odBoxOk 13
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_6 :
    pcp013_odBoxOk 13
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_7 :
    pcp013_odBoxOk 13
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_8 :
    pcp013_odBoxOk 13
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_9 :
    pcp013_odBoxOk 13
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_10 :
    pcp013_odBoxOk 13
      ⟨33, 34, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_11 :
    pcp013_odBoxOk 13
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_12 :
    pcp013_odBoxOk 13
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_13 :
    pcp013_odBoxOk 13
      ⟨36, 37, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_14 :
    pcp013_odBoxOk 13
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_15 :
    pcp013_odBoxOk 13
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_16 :
    pcp013_odBoxOk 13
      ⟨39, 40, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_17 :
    pcp013_odBoxOk 13
      ⟨40, 41, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_18 :
    pcp013_odBoxOk 13
      ⟨41, 43, 2, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_19 :
    pcp013_odBoxOk 13
      ⟨43, 45, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_20 :
    pcp013_odBoxOk 13
      ⟨45, 47, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_21 :
    pcp013_odBoxOk 13
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_22 :
    pcp013_odBoxOk 13
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_23 :
    pcp013_odBoxOk 13
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_24 :
    pcp013_odBoxOk 13
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_25 :
    pcp013_odBoxOk 13
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_26 :
    pcp013_odBoxOk 13
      ⟨57, 61, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_27 :
    pcp013_odBoxOk 13
      ⟨61, 65, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_28 :
    pcp013_odBoxOk 13
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_29 :
    pcp013_odBoxOk 13
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_30 :
    pcp013_odBoxOk 13
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_31 :
    pcp013_odBoxOk 13
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_32 :
    pcp013_odBoxOk 13
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_33 :
    pcp013_odBoxOk 13
      ⟨85, 93, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od13_s0_34 :
    pcp013_odBoxOk 13
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp013_od13_s0_boxes : List OddFastBox :=
  [⟨56, 57, 4, 34, 7, 1, true⟩, ⟨57, 58, 4, 34, 7, 1, true⟩, ⟨58, 59, 4, 34, 8, 1, false⟩,
   ⟨59, 60, 4, 34, 7, 1, false⟩, ⟨60, 61, 4, 33, 6, 1, false⟩, ⟨61, 62, 4, 33, 6, 1, false⟩,
   ⟨62, 63, 4, 33, 6, 1, false⟩, ⟨63, 64, 4, 33, 6, 1, false⟩, ⟨64, 65, 4, 32, 6, 1, false⟩,
   ⟨65, 66, 4, 32, 6, 1, false⟩, ⟨33, 34, 2, 32, 8, 1, false⟩, ⟨34, 35, 2, 31, 7, 1, false⟩,
   ⟨35, 36, 2, 31, 6, 1, false⟩, ⟨36, 37, 2, 30, 6, 1, false⟩, ⟨37, 38, 2, 30, 6, 1, false⟩,
   ⟨38, 39, 2, 29, 6, 1, false⟩, ⟨39, 40, 2, 29, 6, 1, false⟩, ⟨40, 41, 2, 28, 6, 1, false⟩,
   ⟨41, 43, 2, 28, 8, 1, false⟩, ⟨43, 45, 2, 27, 6, 1, false⟩, ⟨45, 47, 2, 26, 7, 0, false⟩,
   ⟨47, 49, 2, 25, 6, 0, false⟩, ⟨49, 51, 2, 24, 6, 0, false⟩, ⟨51, 53, 2, 23, 6, 0, false⟩,
   ⟨53, 55, 2, 22, 5, 0, false⟩, ⟨55, 57, 2, 21, 5, 0, false⟩, ⟨57, 61, 2, 20, 7, 0, false⟩,
   ⟨61, 65, 2, 18, 6, 0, false⟩, ⟨65, 69, 2, 16, 6, 0, false⟩, ⟨69, 73, 2, 14, 6, 0, false⟩,
   ⟨73, 77, 2, 12, 5, 0, false⟩, ⟨77, 81, 2, 10, 5, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩,
   ⟨85, 93, 2, 6, 6, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp013_od13_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 13 48 1 96 2 56 4 pcp013_od13_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od13_s0_34 <|
  checkOddSegFast_nil (by decide)

theorem pcp013_od13_s0 :
    OnRect 2060 2068 5440 5465 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp013_alpha 48 1 13
        56 4 96 2) :=
  pcp013_oddSeg 13 56 4 (by decide) 96 2 (by decide)
    pcp013_od13_s0_boxes rfl pcp013_od13_s0_ok

theorem pcp013_od14_s0_0 :
    pcp013_odBoxOk 14
      ⟨120, 121, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_1 :
    pcp013_odBoxOk 14
      ⟨121, 122, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_2 :
    pcp013_odBoxOk 14
      ⟨122, 123, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_3 :
    pcp013_odBoxOk 14
      ⟨123, 124, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_4 :
    pcp013_odBoxOk 14
      ⟨62, 63, 4, 33, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_5 :
    pcp013_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_6 :
    pcp013_odBoxOk 14
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_7 :
    pcp013_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_8 :
    pcp013_odBoxOk 14
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_9 :
    pcp013_odBoxOk 14
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_10 :
    pcp013_odBoxOk 14
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_11 :
    pcp013_odBoxOk 14
      ⟨69, 70, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_12 :
    pcp013_odBoxOk 14
      ⟨35, 36, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_13 :
    pcp013_odBoxOk 14
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_14 :
    pcp013_odBoxOk 14
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_15 :
    pcp013_odBoxOk 14
      ⟨38, 39, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_16 :
    pcp013_odBoxOk 14
      ⟨39, 40, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_17 :
    pcp013_odBoxOk 14
      ⟨40, 41, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_18 :
    pcp013_odBoxOk 14
      ⟨41, 42, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_19 :
    pcp013_odBoxOk 14
      ⟨42, 43, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_20 :
    pcp013_odBoxOk 14
      ⟨43, 44, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_21 :
    pcp013_odBoxOk 14
      ⟨44, 45, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_22 :
    pcp013_odBoxOk 14
      ⟨45, 46, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_23 :
    pcp013_odBoxOk 14
      ⟨46, 47, 2, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_24 :
    pcp013_odBoxOk 14
      ⟨47, 48, 2, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_25 :
    pcp013_odBoxOk 14
      ⟨48, 49, 2, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_26 :
    pcp013_odBoxOk 14
      ⟨49, 50, 2, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_27 :
    pcp013_odBoxOk 14
      ⟨50, 51, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_28 :
    pcp013_odBoxOk 14
      ⟨51, 52, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_29 :
    pcp013_odBoxOk 14
      ⟨52, 53, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_30 :
    pcp013_odBoxOk 14
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_31 :
    pcp013_odBoxOk 14
      ⟨27, 28, 1, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_32 :
    pcp013_odBoxOk 14
      ⟨28, 29, 1, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_33 :
    pcp013_odBoxOk 14
      ⟨29, 30, 1, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_34 :
    pcp013_odBoxOk 14
      ⟨30, 31, 1, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_35 :
    pcp013_odBoxOk 14
      ⟨31, 32, 1, 17, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_36 :
    pcp013_odBoxOk 14
      ⟨32, 33, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_37 :
    pcp013_odBoxOk 14
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_38 :
    pcp013_odBoxOk 14
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_39 :
    pcp013_odBoxOk 14
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_40 :
    pcp013_odBoxOk 14
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_41 :
    pcp013_odBoxOk 14
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_42 :
    pcp013_odBoxOk 14
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_43 :
    pcp013_odBoxOk 14
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_44 :
    pcp013_odBoxOk 14
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_45 :
    pcp013_odBoxOk 14
      ⟨41, 42, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_46 :
    pcp013_odBoxOk 14
      ⟨42, 43, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_47 :
    pcp013_odBoxOk 14
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_48 :
    pcp013_odBoxOk 14
      ⟨44, 45, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_49 :
    pcp013_odBoxOk 14
      ⟨45, 47, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od14_s0_50 :
    pcp013_odBoxOk 14
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp013_od14_s0_boxes : List OddFastBox :=
  [⟨120, 121, 8, 33, 7, 1, true⟩, ⟨121, 122, 8, 33, 7, 1, true⟩, ⟨122, 123, 8, 33, 6, 1, true⟩,
   ⟨123, 124, 8, 33, 6, 1, true⟩, ⟨62, 63, 4, 33, 9, 1, false⟩, ⟨63, 64, 4, 33, 7, 1, false⟩,
   ⟨64, 65, 4, 32, 6, 1, false⟩, ⟨65, 66, 4, 32, 6, 1, false⟩, ⟨66, 67, 4, 32, 5, 1, false⟩,
   ⟨67, 68, 4, 32, 5, 1, false⟩, ⟨68, 69, 4, 31, 5, 1, false⟩, ⟨69, 70, 4, 31, 5, 1, false⟩,
   ⟨35, 36, 2, 31, 7, 1, false⟩, ⟨36, 37, 2, 30, 7, 1, false⟩, ⟨37, 38, 2, 30, 6, 1, false⟩,
   ⟨38, 39, 2, 29, 5, 1, false⟩, ⟨39, 40, 2, 29, 5, 1, false⟩, ⟨40, 41, 2, 28, 5, 1, false⟩,
   ⟨41, 42, 2, 28, 5, 1, false⟩, ⟨42, 43, 2, 27, 5, 1, false⟩, ⟨43, 44, 2, 27, 5, 1, false⟩,
   ⟨44, 45, 2, 26, 5, 1, false⟩, ⟨45, 46, 2, 26, 5, 1, false⟩, ⟨46, 47, 2, 25, 5, 1, false⟩,
   ⟨47, 48, 2, 25, 5, 1, false⟩, ⟨48, 49, 2, 24, 5, 1, false⟩, ⟨49, 50, 2, 24, 5, 1, false⟩,
   ⟨50, 51, 2, 23, 5, 1, false⟩, ⟨51, 52, 2, 23, 5, 1, false⟩, ⟨52, 53, 2, 22, 7, 0, false⟩,
   ⟨53, 54, 2, 22, 5, 0, false⟩, ⟨27, 28, 1, 21, 7, 1, false⟩, ⟨28, 29, 1, 20, 6, 1, false⟩,
   ⟨29, 30, 1, 19, 5, 1, false⟩, ⟨30, 31, 1, 18, 5, 1, false⟩, ⟨31, 32, 1, 17, 5, 1, false⟩,
   ⟨32, 33, 1, 16, 7, 0, false⟩, ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩,
   ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 38, 1, 11, 5, 0, false⟩,
   ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 41, 1, 8, 5, 0, false⟩,
   ⟨41, 42, 1, 7, 4, 0, false⟩, ⟨42, 43, 1, 6, 4, 0, false⟩, ⟨43, 44, 1, 5, 4, 0, false⟩,
   ⟨44, 45, 1, 4, 3, 0, false⟩, ⟨45, 47, 1, 3, 3, 1, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp013_od14_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 14 48 1 48 1 120 8 pcp013_od14_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od14_s0_50 <|
  checkOddSegFast_nil (by decide)

theorem pcp013_od14_s0 :
    OnRect 2060 2068 5440 5465 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp013_alpha 48 1 14
        120 8 48 1) :=
  pcp013_oddSeg 14 120 8 (by decide) 48 1 (by decide)
    pcp013_od14_s0_boxes rfl pcp013_od14_s0_ok

theorem pcp013_od15_s0_0 :
    pcp013_odBoxOk 15
      ⟨64, 65, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_1 :
    pcp013_odBoxOk 15
      ⟨65, 66, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_2 :
    pcp013_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_3 :
    pcp013_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_4 :
    pcp013_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_5 :
    pcp013_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_6 :
    pcp013_odBoxOk 15
      ⟨35, 36, 2, 31, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_7 :
    pcp013_odBoxOk 15
      ⟨36, 37, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_8 :
    pcp013_odBoxOk 15
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_9 :
    pcp013_odBoxOk 15
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_10 :
    pcp013_odBoxOk 15
      ⟨39, 40, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_11 :
    pcp013_odBoxOk 15
      ⟨40, 41, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_12 :
    pcp013_odBoxOk 15
      ⟨41, 42, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_13 :
    pcp013_odBoxOk 15
      ⟨42, 43, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_14 :
    pcp013_odBoxOk 15
      ⟨43, 44, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_15 :
    pcp013_odBoxOk 15
      ⟨22, 23, 1, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_16 :
    pcp013_odBoxOk 15
      ⟨23, 24, 1, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_17 :
    pcp013_odBoxOk 15
      ⟨24, 25, 1, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_18 :
    pcp013_odBoxOk 15
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_19 :
    pcp013_odBoxOk 15
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_20 :
    pcp013_odBoxOk 15
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_21 :
    pcp013_odBoxOk 15
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_22 :
    pcp013_odBoxOk 15
      ⟨29, 31, 1, 19, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_23 :
    pcp013_odBoxOk 15
      ⟨31, 33, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_24 :
    pcp013_odBoxOk 15
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_25 :
    pcp013_odBoxOk 15
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_26 :
    pcp013_odBoxOk 15
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_27 :
    pcp013_odBoxOk 15
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_28 :
    pcp013_odBoxOk 15
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_29 :
    pcp013_odBoxOk 15
      ⟨43, 47, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od15_s0_30 :
    pcp013_odBoxOk 15
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp013_od15_s0_boxes : List OddFastBox :=
  [⟨64, 65, 4, 32, 6, 1, true⟩, ⟨65, 66, 4, 32, 6, 1, true⟩, ⟨66, 67, 4, 32, 7, 1, false⟩,
   ⟨67, 68, 4, 32, 6, 1, false⟩, ⟨68, 69, 4, 31, 6, 1, false⟩, ⟨69, 70, 4, 31, 6, 1, false⟩,
   ⟨35, 36, 2, 31, 10, 1, false⟩, ⟨36, 37, 2, 30, 8, 1, false⟩, ⟨37, 38, 2, 30, 7, 1, false⟩,
   ⟨38, 39, 2, 29, 6, 1, false⟩, ⟨39, 40, 2, 29, 6, 1, false⟩, ⟨40, 41, 2, 28, 6, 1, false⟩,
   ⟨41, 42, 2, 28, 6, 1, false⟩, ⟨42, 43, 2, 27, 6, 1, false⟩, ⟨43, 44, 2, 27, 6, 1, false⟩,
   ⟨22, 23, 1, 26, 8, 1, false⟩, ⟨23, 24, 1, 25, 6, 1, false⟩, ⟨24, 25, 1, 24, 7, 0, false⟩,
   ⟨25, 26, 1, 23, 6, 0, false⟩, ⟨26, 27, 1, 22, 6, 0, false⟩, ⟨27, 28, 1, 21, 6, 0, false⟩,
   ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 31, 1, 19, 8, 0, false⟩, ⟨31, 33, 1, 17, 6, 0, false⟩,
   ⟨33, 35, 1, 15, 6, 0, false⟩, ⟨35, 37, 1, 13, 6, 0, false⟩, ⟨37, 39, 1, 11, 5, 0, false⟩,
   ⟨39, 41, 1, 9, 5, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 47, 1, 5, 5, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp013_od15_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 15 48 1 48 1 64 4 pcp013_od15_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od15_s0_30 <|
  checkOddSegFast_nil (by decide)

theorem pcp013_od15_s0 :
    OnRect 2060 2068 5440 5465 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp013_alpha 48 1 15
        64 4 48 1) :=
  pcp013_oddSeg 15 64 4 (by decide) 48 1 (by decide)
    pcp013_od15_s0_boxes rfl pcp013_od15_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
