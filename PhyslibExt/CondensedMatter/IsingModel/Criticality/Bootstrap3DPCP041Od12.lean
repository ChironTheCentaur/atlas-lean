/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP041Core

/-!
# Parent Odd Continuum Chunk 12 for `[64/125,4111/8000]x[133/100,267/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp041_od13_s0_0 :
    pcp041_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_1 :
    pcp041_odBoxOk 13
      ⟨57, 58, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_2 :
    pcp041_odBoxOk 13
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_3 :
    pcp041_odBoxOk 13
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_4 :
    pcp041_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_5 :
    pcp041_odBoxOk 13
      ⟨61, 62, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_6 :
    pcp041_odBoxOk 13
      ⟨62, 63, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_7 :
    pcp041_odBoxOk 13
      ⟨63, 64, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_8 :
    pcp041_odBoxOk 13
      ⟨64, 65, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_9 :
    pcp041_odBoxOk 13
      ⟨65, 66, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_10 :
    pcp041_odBoxOk 13
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_11 :
    pcp041_odBoxOk 13
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_12 :
    pcp041_odBoxOk 13
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_13 :
    pcp041_odBoxOk 13
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_14 :
    pcp041_odBoxOk 13
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_15 :
    pcp041_odBoxOk 13
      ⟨71, 72, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_16 :
    pcp041_odBoxOk 13
      ⟨72, 73, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_17 :
    pcp041_odBoxOk 13
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_18 :
    pcp041_odBoxOk 13
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_19 :
    pcp041_odBoxOk 13
      ⟨77, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_20 :
    pcp041_odBoxOk 13
      ⟨79, 81, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_21 :
    pcp041_odBoxOk 13
      ⟨81, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_22 :
    pcp041_odBoxOk 13
      ⟨83, 85, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_23 :
    pcp041_odBoxOk 13
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_24 :
    pcp041_odBoxOk 13
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_25 :
    pcp041_odBoxOk 13
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_26 :
    pcp041_odBoxOk 13
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_27 :
    pcp041_odBoxOk 13
      ⟨93, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_28 :
    pcp041_odBoxOk 13
      ⟨97, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_29 :
    pcp041_odBoxOk 13
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_30 :
    pcp041_odBoxOk 13
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_31 :
    pcp041_odBoxOk 13
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_32 :
    pcp041_odBoxOk 13
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_33 :
    pcp041_odBoxOk 13
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_34 :
    pcp041_odBoxOk 13
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_35 :
    pcp041_odBoxOk 13
      ⟨125, 129, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_36 :
    pcp041_odBoxOk 13
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_37 :
    pcp041_odBoxOk 13
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_38 :
    pcp041_odBoxOk 13
      ⟨137, 145, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_39 :
    pcp041_odBoxOk 13
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_40 :
    pcp041_odBoxOk 13
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_41 :
    pcp041_odBoxOk 13
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_42 :
    pcp041_odBoxOk 13
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_43 :
    pcp041_odBoxOk 13
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od13_s0_44 :
    pcp041_odBoxOk 13
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp041_od13_s0_boxes : List OddFastBox :=
  [⟨56, 57, 4, 34, 8, 1, true⟩, ⟨57, 58, 4, 34, 7, 1, true⟩, ⟨58, 59, 4, 34, 7, 1, false⟩,
   ⟨59, 60, 4, 34, 7, 1, false⟩, ⟨60, 61, 4, 33, 7, 1, false⟩, ⟨61, 62, 4, 33, 8, 1, false⟩,
   ⟨62, 63, 4, 33, 8, 1, false⟩, ⟨63, 64, 4, 33, 8, 1, false⟩, ⟨64, 65, 4, 32, 8, 1, false⟩,
   ⟨65, 66, 4, 32, 7, 1, false⟩, ⟨66, 67, 4, 32, 7, 1, false⟩, ⟨67, 68, 4, 32, 6, 1, false⟩,
   ⟨68, 69, 4, 31, 6, 1, false⟩, ⟨69, 70, 4, 31, 6, 1, false⟩, ⟨70, 71, 4, 31, 6, 1, false⟩,
   ⟨71, 72, 4, 31, 5, 1, false⟩, ⟨72, 73, 4, 30, 5, 1, false⟩, ⟨73, 75, 4, 30, 7, 1, false⟩,
   ⟨75, 77, 4, 30, 6, 1, false⟩, ⟨77, 79, 4, 29, 6, 1, false⟩, ⟨79, 81, 4, 29, 6, 1, false⟩,
   ⟨81, 83, 4, 28, 5, 1, false⟩, ⟨83, 85, 4, 28, 5, 1, false⟩, ⟨85, 87, 4, 27, 6, 0, false⟩,
   ⟨87, 89, 4, 27, 6, 0, false⟩, ⟨89, 91, 4, 26, 5, 0, false⟩, ⟨91, 93, 4, 26, 5, 0, false⟩,
   ⟨93, 97, 4, 25, 7, 1, false⟩, ⟨97, 101, 4, 24, 6, 1, false⟩, ⟨101, 105, 4, 23, 6, 0, false⟩,
   ⟨105, 109, 4, 22, 6, 0, false⟩, ⟨109, 113, 4, 21, 5, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩,
   ⟨117, 121, 4, 19, 5, 0, false⟩, ⟨121, 125, 4, 18, 5, 0, false⟩, ⟨125, 129, 4, 17, 4, 0, false⟩,
   ⟨129, 133, 4, 16, 4, 0, false⟩, ⟨133, 137, 4, 15, 4, 0, false⟩, ⟨137, 145, 4, 14, 7, 1, false⟩,
   ⟨145, 153, 4, 12, 6, 0, false⟩, ⟨153, 161, 4, 10, 5, 0, false⟩, ⟨161, 169, 4, 8, 5, 0, false⟩,
   ⟨169, 177, 4, 6, 5, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩, ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp041_od13_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 13 48 1 384 8 56 4 pcp041_od13_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od13_s0_44 <|
  checkOddSegFast_nil (by decide)

theorem pcp041_od13_s0 :
    OnRect 4096 4111 10640 10680 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp041_alpha 48 1 13
        56 4 384 8) :=
  pcp041_oddSeg 13 56 4 (by decide) 384 8 (by decide)
    pcp041_od13_s0_boxes rfl pcp041_od13_s0_ok

theorem pcp041_od14_s0_0 :
    pcp041_odBoxOk 14
      ⟨60, 61, 4, 33, 9, 4, true⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_1 :
    pcp041_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_2 :
    pcp041_odBoxOk 14
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_3 :
    pcp041_odBoxOk 14
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_4 :
    pcp041_odBoxOk 14
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_5 :
    pcp041_odBoxOk 14
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_6 :
    pcp041_odBoxOk 14
      ⟨33, 34, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_7 :
    pcp041_odBoxOk 14
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_8 :
    pcp041_odBoxOk 14
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_9 :
    pcp041_odBoxOk 14
      ⟨36, 37, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_10 :
    pcp041_odBoxOk 14
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_11 :
    pcp041_odBoxOk 14
      ⟨38, 39, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_12 :
    pcp041_odBoxOk 14
      ⟨39, 40, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_13 :
    pcp041_odBoxOk 14
      ⟨40, 41, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_14 :
    pcp041_odBoxOk 14
      ⟨41, 42, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_15 :
    pcp041_odBoxOk 14
      ⟨42, 43, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_16 :
    pcp041_odBoxOk 14
      ⟨43, 44, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_17 :
    pcp041_odBoxOk 14
      ⟨44, 45, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_18 :
    pcp041_odBoxOk 14
      ⟨45, 46, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_19 :
    pcp041_odBoxOk 14
      ⟨46, 47, 2, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_20 :
    pcp041_odBoxOk 14
      ⟨47, 48, 2, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_21 :
    pcp041_odBoxOk 14
      ⟨48, 49, 2, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_22 :
    pcp041_odBoxOk 14
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_23 :
    pcp041_odBoxOk 14
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_24 :
    pcp041_odBoxOk 14
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_25 :
    pcp041_odBoxOk 14
      ⟨26, 27, 1, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_26 :
    pcp041_odBoxOk 14
      ⟨27, 28, 1, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_27 :
    pcp041_odBoxOk 14
      ⟨28, 29, 1, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_28 :
    pcp041_odBoxOk 14
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_29 :
    pcp041_odBoxOk 14
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_30 :
    pcp041_odBoxOk 14
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_31 :
    pcp041_odBoxOk 14
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_32 :
    pcp041_odBoxOk 14
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_33 :
    pcp041_odBoxOk 14
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_34 :
    pcp041_odBoxOk 14
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_35 :
    pcp041_odBoxOk 14
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_36 :
    pcp041_odBoxOk 14
      ⟨37, 38, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_37 :
    pcp041_odBoxOk 14
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_38 :
    pcp041_odBoxOk 14
      ⟨39, 41, 1, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_39 :
    pcp041_odBoxOk 14
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_40 :
    pcp041_odBoxOk 14
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_41 :
    pcp041_odBoxOk 14
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od14_s0_42 :
    pcp041_odBoxOk 14
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp041_od14_s0_boxes : List OddFastBox :=
  [⟨60, 61, 4, 33, 9, 4, true⟩, ⟨61, 62, 4, 33, 7, 1, true⟩, ⟨62, 63, 4, 33, 6, 1, false⟩,
   ⟨63, 64, 4, 33, 6, 1, false⟩, ⟨64, 65, 4, 32, 6, 1, false⟩, ⟨65, 66, 4, 32, 5, 1, false⟩,
   ⟨33, 34, 2, 32, 8, 1, false⟩, ⟨34, 35, 2, 31, 7, 1, false⟩, ⟨35, 36, 2, 31, 6, 1, false⟩,
   ⟨36, 37, 2, 30, 6, 1, false⟩, ⟨37, 38, 2, 30, 6, 1, false⟩, ⟨38, 39, 2, 29, 5, 1, false⟩,
   ⟨39, 40, 2, 29, 5, 1, false⟩, ⟨40, 41, 2, 28, 5, 1, false⟩, ⟨41, 42, 2, 28, 5, 1, false⟩,
   ⟨42, 43, 2, 27, 5, 1, false⟩, ⟨43, 44, 2, 27, 5, 1, false⟩, ⟨44, 45, 2, 26, 5, 1, false⟩,
   ⟨45, 46, 2, 26, 5, 1, false⟩, ⟨46, 47, 2, 25, 5, 1, false⟩, ⟨47, 48, 2, 25, 5, 1, false⟩,
   ⟨48, 49, 2, 24, 5, 1, false⟩, ⟨49, 50, 2, 24, 6, 0, false⟩, ⟨50, 51, 2, 23, 6, 0, false⟩,
   ⟨51, 52, 2, 23, 5, 0, false⟩, ⟨26, 27, 1, 22, 7, 1, false⟩, ⟨27, 28, 1, 21, 6, 1, false⟩,
   ⟨28, 29, 1, 20, 6, 1, false⟩, ⟨29, 30, 1, 19, 7, 0, false⟩, ⟨30, 31, 1, 18, 6, 0, false⟩,
   ⟨31, 32, 1, 17, 5, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩,
   ⟨37, 38, 1, 11, 4, 0, false⟩, ⟨38, 39, 1, 10, 4, 0, false⟩, ⟨39, 41, 1, 9, 6, 1, false⟩,
   ⟨41, 43, 1, 7, 6, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp041_od14_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 14 48 1 96 2 60 4 pcp041_od14_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od14_s0_42 <|
  checkOddSegFast_nil (by decide)

theorem pcp041_od14_s0 :
    OnRect 4096 4111 10640 10680 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp041_alpha 48 1 14
        60 4 96 2) :=
  pcp041_oddSeg 14 60 4 (by decide) 96 2 (by decide)
    pcp041_od14_s0_boxes rfl pcp041_od14_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
