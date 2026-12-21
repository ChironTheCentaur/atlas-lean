/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP021Core

/-!
# Parent Odd Continuum Chunk 14 for `[103/200,517/1000]x[1377/1000,2759/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp021_od18_s0_0 :
    pcp021_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_1 :
    pcp021_odBoxOk 18
      ⟨77, 78, 4, 29, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_2 :
    pcp021_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_3 :
    pcp021_odBoxOk 18
      ⟨79, 80, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_4 :
    pcp021_odBoxOk 18
      ⟨40, 41, 2, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_5 :
    pcp021_odBoxOk 18
      ⟨41, 42, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_6 :
    pcp021_odBoxOk 18
      ⟨42, 43, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_7 :
    pcp021_odBoxOk 18
      ⟨43, 44, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_8 :
    pcp021_odBoxOk 18
      ⟨44, 45, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_9 :
    pcp021_odBoxOk 18
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_10 :
    pcp021_odBoxOk 18
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_11 :
    pcp021_odBoxOk 18
      ⟨47, 49, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_12 :
    pcp021_odBoxOk 18
      ⟨49, 51, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_13 :
    pcp021_odBoxOk 18
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_14 :
    pcp021_odBoxOk 18
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_15 :
    pcp021_odBoxOk 18
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_16 :
    pcp021_odBoxOk 18
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_17 :
    pcp021_odBoxOk 18
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_18 :
    pcp021_odBoxOk 18
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_19 :
    pcp021_odBoxOk 18
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_20 :
    pcp021_odBoxOk 18
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_21 :
    pcp021_odBoxOk 18
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_22 :
    pcp021_odBoxOk 18
      ⟨69, 73, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_23 :
    pcp021_odBoxOk 18
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_24 :
    pcp021_odBoxOk 18
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_25 :
    pcp021_odBoxOk 18
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_26 :
    pcp021_odBoxOk 18
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_27 :
    pcp021_odBoxOk 18
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od18_s0_28 :
    pcp021_odBoxOk 18
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp021_od18_s0_boxes : List OddFastBox :=
  [⟨76, 77, 4, 29, 7, 1, true⟩, ⟨77, 78, 4, 29, 6, 1, true⟩, ⟨78, 79, 4, 29, 6, 1, false⟩,
   ⟨79, 80, 4, 29, 6, 1, false⟩, ⟨40, 41, 2, 28, 8, 1, false⟩, ⟨41, 42, 2, 28, 6, 1, false⟩,
   ⟨42, 43, 2, 27, 6, 1, false⟩, ⟨43, 44, 2, 27, 6, 1, false⟩, ⟨44, 45, 2, 26, 7, 0, false⟩,
   ⟨45, 46, 2, 26, 6, 0, false⟩, ⟨46, 47, 2, 25, 5, 0, false⟩, ⟨47, 49, 2, 25, 7, 1, false⟩,
   ⟨49, 51, 2, 24, 7, 0, false⟩, ⟨51, 53, 2, 23, 6, 0, false⟩, ⟨53, 55, 2, 22, 6, 0, false⟩,
   ⟨55, 57, 2, 21, 5, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩,
   ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩,
   ⟨67, 69, 2, 15, 4, 0, false⟩, ⟨69, 73, 2, 14, 7, 1, false⟩, ⟨73, 77, 2, 12, 6, 0, false⟩,
   ⟨77, 81, 2, 10, 6, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩,
   ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp021_od18_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 18 48 1 192 4 76 4 pcp021_od18_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od18_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od18_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 18
        76 4 192 4) :=
  pcp021_oddSeg 18 76 4 (by decide) 192 4 (by decide)
    pcp021_od18_s0_boxes rfl pcp021_od18_s0_ok

theorem pcp021_od19_s0_0 :
    pcp021_odBoxOk 19
      ⟨80, 81, 4, 28, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_1 :
    pcp021_odBoxOk 19
      ⟨81, 82, 4, 28, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_2 :
    pcp021_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_3 :
    pcp021_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_4 :
    pcp021_odBoxOk 19
      ⟨84, 85, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_5 :
    pcp021_odBoxOk 19
      ⟨85, 86, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_6 :
    pcp021_odBoxOk 19
      ⟨43, 44, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_7 :
    pcp021_odBoxOk 19
      ⟨44, 45, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_8 :
    pcp021_odBoxOk 19
      ⟨45, 46, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_9 :
    pcp021_odBoxOk 19
      ⟨46, 47, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_10 :
    pcp021_odBoxOk 19
      ⟨47, 48, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_11 :
    pcp021_odBoxOk 19
      ⟨48, 49, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_12 :
    pcp021_odBoxOk 19
      ⟨49, 50, 2, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_13 :
    pcp021_odBoxOk 19
      ⟨50, 51, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_14 :
    pcp021_odBoxOk 19
      ⟨51, 52, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_15 :
    pcp021_odBoxOk 19
      ⟨52, 53, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_16 :
    pcp021_odBoxOk 19
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_17 :
    pcp021_odBoxOk 19
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_18 :
    pcp021_odBoxOk 19
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_19 :
    pcp021_odBoxOk 19
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_20 :
    pcp021_odBoxOk 19
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_21 :
    pcp021_odBoxOk 19
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_22 :
    pcp021_odBoxOk 19
      ⟨59, 61, 2, 19, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_23 :
    pcp021_odBoxOk 19
      ⟨61, 63, 2, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_24 :
    pcp021_odBoxOk 19
      ⟨63, 65, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_25 :
    pcp021_odBoxOk 19
      ⟨65, 67, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_26 :
    pcp021_odBoxOk 19
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_27 :
    pcp021_odBoxOk 19
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_28 :
    pcp021_odBoxOk 19
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_29 :
    pcp021_odBoxOk 19
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_30 :
    pcp021_odBoxOk 19
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_31 :
    pcp021_odBoxOk 19
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_32 :
    pcp021_odBoxOk 19
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_33 :
    pcp021_odBoxOk 19
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_34 :
    pcp021_odBoxOk 19
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_35 :
    pcp021_odBoxOk 19
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_36 :
    pcp021_odBoxOk 19
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_37 :
    pcp021_odBoxOk 19
      ⟨89, 93, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od19_s0_38 :
    pcp021_odBoxOk 19
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp021_od19_s0_boxes : List OddFastBox :=
  [⟨80, 81, 4, 28, 6, 1, true⟩, ⟨81, 82, 4, 28, 6, 1, true⟩, ⟨82, 83, 4, 28, 6, 1, false⟩,
   ⟨83, 84, 4, 28, 6, 1, false⟩, ⟨84, 85, 4, 27, 6, 1, false⟩, ⟨85, 86, 4, 27, 5, 1, false⟩,
   ⟨43, 44, 2, 27, 8, 1, false⟩, ⟨44, 45, 2, 26, 7, 1, false⟩, ⟨45, 46, 2, 26, 6, 1, false⟩,
   ⟨46, 47, 2, 25, 6, 1, false⟩, ⟨47, 48, 2, 25, 6, 1, false⟩, ⟨48, 49, 2, 24, 6, 1, false⟩,
   ⟨49, 50, 2, 24, 5, 1, false⟩, ⟨50, 51, 2, 23, 5, 1, false⟩, ⟨51, 52, 2, 23, 5, 1, false⟩,
   ⟨52, 53, 2, 22, 7, 0, false⟩, ⟨53, 54, 2, 22, 6, 0, false⟩, ⟨54, 55, 2, 21, 6, 0, false⟩,
   ⟨55, 56, 2, 21, 5, 0, false⟩, ⟨56, 57, 2, 20, 5, 0, false⟩, ⟨57, 58, 2, 20, 5, 0, false⟩,
   ⟨58, 59, 2, 19, 5, 0, false⟩, ⟨59, 61, 2, 19, 8, 1, false⟩, ⟨61, 63, 2, 18, 7, 1, false⟩,
   ⟨63, 65, 2, 17, 6, 1, false⟩, ⟨65, 67, 2, 16, 7, 0, false⟩, ⟨67, 69, 2, 15, 6, 0, false⟩,
   ⟨69, 71, 2, 14, 6, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩, ⟨73, 75, 2, 12, 5, 0, false⟩,
   ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 79, 2, 10, 5, 0, false⟩, ⟨79, 81, 2, 9, 5, 0, false⟩,
   ⟨81, 83, 2, 8, 5, 0, false⟩, ⟨83, 85, 2, 7, 5, 0, false⟩, ⟨85, 87, 2, 6, 4, 0, false⟩,
   ⟨87, 89, 2, 5, 4, 0, false⟩, ⟨89, 93, 2, 4, 4, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp021_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 19 48 1 96 2 80 4 pcp021_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od19_s0_38 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od19_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 19
        80 4 96 2) :=
  pcp021_oddSeg 19 80 4 (by decide) 96 2 (by decide)
    pcp021_od19_s0_boxes rfl pcp021_od19_s0_ok

theorem pcp021_od20_s0_0 :
    pcp021_odBoxOk 20
      ⟨84, 85, 4, 27, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_1 :
    pcp021_odBoxOk 20
      ⟨85, 87, 4, 27, 9, 4, true⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_2 :
    pcp021_odBoxOk 20
      ⟨87, 89, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_3 :
    pcp021_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_4 :
    pcp021_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_5 :
    pcp021_odBoxOk 20
      ⟨93, 95, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_6 :
    pcp021_odBoxOk 20
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_7 :
    pcp021_odBoxOk 20
      ⟨97, 101, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_8 :
    pcp021_odBoxOk 20
      ⟨101, 105, 4, 23, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_9 :
    pcp021_odBoxOk 20
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_10 :
    pcp021_odBoxOk 20
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_11 :
    pcp021_odBoxOk 20
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_12 :
    pcp021_odBoxOk 20
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_13 :
    pcp021_odBoxOk 20
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_14 :
    pcp021_odBoxOk 20
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_15 :
    pcp021_odBoxOk 20
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_16 :
    pcp021_odBoxOk 20
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_17 :
    pcp021_odBoxOk 20
      ⟨137, 145, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_18 :
    pcp021_odBoxOk 20
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_19 :
    pcp021_odBoxOk 20
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_20 :
    pcp021_odBoxOk 20
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_21 :
    pcp021_odBoxOk 20
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_22 :
    pcp021_odBoxOk 20
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od20_s0_23 :
    pcp021_odBoxOk 20
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp021_od20_s0_boxes : List OddFastBox :=
  [⟨84, 85, 4, 27, 6, 1, true⟩, ⟨85, 87, 4, 27, 9, 4, true⟩, ⟨87, 89, 4, 27, 8, 1, false⟩,
   ⟨89, 91, 4, 26, 6, 1, false⟩, ⟨91, 93, 4, 26, 6, 1, false⟩, ⟨93, 95, 4, 25, 7, 0, false⟩,
   ⟨95, 97, 4, 25, 6, 0, false⟩, ⟨97, 101, 4, 24, 8, 1, false⟩, ⟨101, 105, 4, 23, 9, 0, false⟩,
   ⟨105, 109, 4, 22, 6, 0, false⟩, ⟨109, 113, 4, 21, 6, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩,
   ⟨117, 121, 4, 19, 5, 0, false⟩, ⟨121, 125, 4, 18, 5, 0, false⟩, ⟨125, 129, 4, 17, 5, 0, false⟩,
   ⟨129, 133, 4, 16, 5, 0, false⟩, ⟨133, 137, 4, 15, 5, 0, false⟩, ⟨137, 145, 4, 14, 7, 1, false⟩,
   ⟨145, 153, 4, 12, 6, 0, false⟩, ⟨153, 161, 4, 10, 6, 0, false⟩, ⟨161, 169, 4, 8, 5, 0, false⟩,
   ⟨169, 177, 4, 6, 5, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩, ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp021_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 20 48 1 384 8 84 4 pcp021_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od20_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od20_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 20
        84 4 384 8) :=
  pcp021_oddSeg 20 84 4 (by decide) 384 8 (by decide)
    pcp021_od20_s0_boxes rfl pcp021_od20_s0_ok

theorem pcp021_od21_s0_0 :
    pcp021_odBoxOk 21
      ⟨88, 89, 4, 26, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_1 :
    pcp021_odBoxOk 21
      ⟨89, 90, 4, 26, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_2 :
    pcp021_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_3 :
    pcp021_odBoxOk 21
      ⟨91, 92, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_4 :
    pcp021_odBoxOk 21
      ⟨46, 47, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_5 :
    pcp021_odBoxOk 21
      ⟨47, 48, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_6 :
    pcp021_odBoxOk 21
      ⟨48, 49, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_7 :
    pcp021_odBoxOk 21
      ⟨49, 50, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_8 :
    pcp021_odBoxOk 21
      ⟨50, 51, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_9 :
    pcp021_odBoxOk 21
      ⟨51, 52, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_10 :
    pcp021_odBoxOk 21
      ⟨52, 53, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_11 :
    pcp021_odBoxOk 21
      ⟨53, 54, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_12 :
    pcp021_odBoxOk 21
      ⟨54, 55, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_13 :
    pcp021_odBoxOk 21
      ⟨55, 56, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_14 :
    pcp021_odBoxOk 21
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_15 :
    pcp021_odBoxOk 21
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_16 :
    pcp021_odBoxOk 21
      ⟨58, 59, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_17 :
    pcp021_odBoxOk 21
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_18 :
    pcp021_odBoxOk 21
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_19 :
    pcp021_odBoxOk 21
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_20 :
    pcp021_odBoxOk 21
      ⟨31, 32, 1, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_21 :
    pcp021_odBoxOk 21
      ⟨32, 33, 1, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_22 :
    pcp021_odBoxOk 21
      ⟨33, 34, 1, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_23 :
    pcp021_odBoxOk 21
      ⟨34, 35, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_24 :
    pcp021_odBoxOk 21
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_25 :
    pcp021_odBoxOk 21
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_26 :
    pcp021_odBoxOk 21
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_27 :
    pcp021_odBoxOk 21
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_28 :
    pcp021_odBoxOk 21
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_29 :
    pcp021_odBoxOk 21
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_30 :
    pcp021_odBoxOk 21
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_31 :
    pcp021_odBoxOk 21
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_32 :
    pcp021_odBoxOk 21
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_33 :
    pcp021_odBoxOk 21
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_34 :
    pcp021_odBoxOk 21
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od21_s0_35 :
    pcp021_odBoxOk 21
      ⟨46, 48, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp021_od21_s0_boxes : List OddFastBox :=
  [⟨88, 89, 4, 26, 6, 1, true⟩, ⟨89, 90, 4, 26, 6, 1, true⟩, ⟨90, 91, 4, 26, 6, 1, false⟩,
   ⟨91, 92, 4, 26, 6, 1, false⟩, ⟨46, 47, 2, 25, 8, 1, false⟩, ⟨47, 48, 2, 25, 7, 1, false⟩,
   ⟨48, 49, 2, 24, 6, 1, false⟩, ⟨49, 50, 2, 24, 6, 1, false⟩, ⟨50, 51, 2, 23, 6, 1, false⟩,
   ⟨51, 52, 2, 23, 6, 1, false⟩, ⟨52, 53, 2, 22, 5, 1, false⟩, ⟨53, 54, 2, 22, 5, 1, false⟩,
   ⟨54, 55, 2, 21, 5, 1, false⟩, ⟨55, 56, 2, 21, 7, 0, false⟩, ⟨56, 57, 2, 20, 6, 0, false⟩,
   ⟨57, 58, 2, 20, 6, 0, false⟩, ⟨58, 59, 2, 19, 6, 0, false⟩, ⟨59, 60, 2, 19, 5, 0, false⟩,
   ⟨60, 61, 2, 18, 5, 0, false⟩, ⟨61, 62, 2, 18, 5, 0, false⟩, ⟨31, 32, 1, 17, 7, 1, false⟩,
   ⟨32, 33, 1, 16, 7, 1, false⟩, ⟨33, 34, 1, 15, 6, 1, false⟩, ⟨34, 35, 1, 14, 7, 0, false⟩,
   ⟨35, 36, 1, 13, 6, 0, false⟩, ⟨36, 37, 1, 12, 6, 0, false⟩, ⟨37, 38, 1, 11, 5, 0, false⟩,
   ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 41, 1, 8, 5, 0, false⟩,
   ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 4, 0, false⟩,
   ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 48, 1, 2, 2, 1, false⟩]
theorem pcp021_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 21 48 1 48 1 88 4 pcp021_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od21_s0_35 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od21_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 21
        88 4 48 1) :=
  pcp021_oddSeg 21 88 4 (by decide) 48 1 (by decide)
    pcp021_od21_s0_boxes rfl pcp021_od21_s0_ok

theorem pcp021_od22_s0_0 :
    pcp021_odBoxOk 22
      ⟨46, 47, 2, 25, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_1 :
    pcp021_odBoxOk 22
      ⟨94, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_2 :
    pcp021_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_3 :
    pcp021_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_4 :
    pcp021_odBoxOk 22
      ⟨99, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_5 :
    pcp021_odBoxOk 22
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_6 :
    pcp021_odBoxOk 22
      ⟨103, 107, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_7 :
    pcp021_odBoxOk 22
      ⟨107, 111, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_8 :
    pcp021_odBoxOk 22
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_9 :
    pcp021_odBoxOk 22
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_10 :
    pcp021_odBoxOk 22
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_11 :
    pcp021_odBoxOk 22
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_12 :
    pcp021_odBoxOk 22
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_13 :
    pcp021_odBoxOk 22
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_14 :
    pcp021_odBoxOk 22
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_15 :
    pcp021_odBoxOk 22
      ⟨139, 147, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_16 :
    pcp021_odBoxOk 22
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_17 :
    pcp021_odBoxOk 22
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_18 :
    pcp021_odBoxOk 22
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_19 :
    pcp021_odBoxOk 22
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_20 :
    pcp021_odBoxOk 22
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od22_s0_21 :
    pcp021_odBoxOk 22
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp021_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 8, 4, true⟩, ⟨94, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 7, 1, false⟩,
   ⟨97, 99, 4, 24, 6, 1, false⟩, ⟨99, 101, 4, 24, 7, 0, false⟩, ⟨101, 103, 4, 23, 6, 0, false⟩,
   ⟨103, 107, 4, 23, 7, 1, false⟩, ⟨107, 111, 4, 22, 7, 0, false⟩, ⟨111, 115, 4, 21, 6, 0, false⟩,
   ⟨115, 119, 4, 20, 6, 0, false⟩, ⟨119, 123, 4, 19, 5, 0, false⟩, ⟨123, 127, 4, 18, 5, 0, false⟩,
   ⟨127, 131, 4, 17, 5, 0, false⟩, ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩,
   ⟨139, 147, 4, 14, 8, 0, false⟩, ⟨147, 155, 4, 12, 6, 0, false⟩, ⟨155, 163, 4, 10, 6, 0, false⟩,
   ⟨163, 171, 4, 8, 5, 0, false⟩, ⟨171, 179, 4, 6, 5, 0, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩,
   ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp021_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 22 48 1 384 8 46 2 pcp021_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od22_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od22_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 22
        46 2 384 8) :=
  pcp021_oddSeg 22 46 2 (by decide) 384 8 (by decide)
    pcp021_od22_s0_boxes rfl pcp021_od22_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
