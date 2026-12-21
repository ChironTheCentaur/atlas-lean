/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP103Core

/-!
# Parent Odd Continuum Chunk 14 for `[64/125,1027/2000]x[219/160,1101/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp103_od20_s0_0 :
    pcp103_odBoxOk 20
      ⟨42, 43, 2, 27, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_1 :
    pcp103_odBoxOk 20
      ⟨43, 44, 2, 27, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_2 :
    pcp103_odBoxOk 20
      ⟨44, 45, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_3 :
    pcp103_odBoxOk 20
      ⟨45, 46, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_4 :
    pcp103_odBoxOk 20
      ⟨46, 47, 2, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_5 :
    pcp103_odBoxOk 20
      ⟨47, 49, 2, 25, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_6 :
    pcp103_odBoxOk 20
      ⟨49, 51, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_7 :
    pcp103_odBoxOk 20
      ⟨51, 53, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_8 :
    pcp103_odBoxOk 20
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_9 :
    pcp103_odBoxOk 20
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_10 :
    pcp103_odBoxOk 20
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_11 :
    pcp103_odBoxOk 20
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_12 :
    pcp103_odBoxOk 20
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_13 :
    pcp103_odBoxOk 20
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_14 :
    pcp103_odBoxOk 20
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_15 :
    pcp103_odBoxOk 20
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_16 :
    pcp103_odBoxOk 20
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_17 :
    pcp103_odBoxOk 20
      ⟨71, 75, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_18 :
    pcp103_odBoxOk 20
      ⟨75, 79, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_19 :
    pcp103_odBoxOk 20
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_20 :
    pcp103_odBoxOk 20
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_21 :
    pcp103_odBoxOk 20
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od20_s0_22 :
    pcp103_odBoxOk 20
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp103_od20_s0_boxes : List OddFastBox :=
  [⟨42, 43, 2, 27, 8, 4, true⟩, ⟨43, 44, 2, 27, 12, 1, false⟩, ⟨44, 45, 2, 26, 6, 1, false⟩,
   ⟨45, 46, 2, 26, 5, 1, false⟩, ⟨46, 47, 2, 25, 5, 1, false⟩, ⟨47, 49, 2, 25, 9, 1, false⟩,
   ⟨49, 51, 2, 24, 6, 1, false⟩, ⟨51, 53, 2, 23, 6, 1, false⟩, ⟨53, 55, 2, 22, 7, 0, false⟩,
   ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩,
   ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 75, 2, 13, 7, 1, false⟩,
   ⟨75, 79, 2, 11, 7, 0, false⟩, ⟨79, 83, 2, 9, 6, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩,
   ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp103_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 20 48 1 96 2 42 2 pcp103_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od20_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp103_od20_s0 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 20
        42 2 96 2) :=
  pcp103_oddSeg 20 42 2 (by decide) 96 2 (by decide)
    pcp103_od20_s0_boxes rfl pcp103_od20_s0_ok

theorem pcp103_od21_s0_0 :
    pcp103_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_1 :
    pcp103_odBoxOk 21
      ⟨90, 91, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_2 :
    pcp103_odBoxOk 21
      ⟨91, 93, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_3 :
    pcp103_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_4 :
    pcp103_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_5 :
    pcp103_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_6 :
    pcp103_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_7 :
    pcp103_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_8 :
    pcp103_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_9 :
    pcp103_odBoxOk 21
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_10 :
    pcp103_odBoxOk 21
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_11 :
    pcp103_odBoxOk 21
      ⟨109, 111, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_12 :
    pcp103_odBoxOk 21
      ⟨111, 113, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_13 :
    pcp103_odBoxOk 21
      ⟨113, 115, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_14 :
    pcp103_odBoxOk 21
      ⟨115, 117, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_15 :
    pcp103_odBoxOk 21
      ⟨117, 121, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_16 :
    pcp103_odBoxOk 21
      ⟨121, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_17 :
    pcp103_odBoxOk 21
      ⟨125, 129, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_18 :
    pcp103_odBoxOk 21
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_19 :
    pcp103_odBoxOk 21
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_20 :
    pcp103_odBoxOk 21
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_21 :
    pcp103_odBoxOk 21
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_22 :
    pcp103_odBoxOk 21
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_23 :
    pcp103_odBoxOk 21
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_24 :
    pcp103_odBoxOk 21
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_25 :
    pcp103_odBoxOk 21
      ⟨157, 165, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_26 :
    pcp103_odBoxOk 21
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_27 :
    pcp103_odBoxOk 21
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_28 :
    pcp103_odBoxOk 21
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od21_s0_29 :
    pcp103_odBoxOk 21
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp103_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 7, 1, true⟩, ⟨90, 91, 4, 26, 5, 1, false⟩, ⟨91, 93, 4, 26, 8, 1, false⟩,
   ⟨93, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 6, 1, false⟩, ⟨97, 99, 4, 24, 6, 1, false⟩,
   ⟨99, 101, 4, 24, 6, 1, false⟩, ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩,
   ⟨105, 107, 4, 22, 6, 1, false⟩, ⟨107, 109, 4, 22, 6, 1, false⟩, ⟨109, 111, 4, 21, 5, 1, false⟩,
   ⟨111, 113, 4, 21, 5, 1, false⟩, ⟨113, 115, 4, 20, 5, 1, false⟩, ⟨115, 117, 4, 20, 5, 1, false⟩,
   ⟨117, 121, 4, 19, 7, 1, false⟩, ⟨121, 125, 4, 18, 6, 1, false⟩, ⟨125, 129, 4, 17, 6, 1, false⟩,
   ⟨129, 133, 4, 16, 6, 0, false⟩, ⟨133, 137, 4, 15, 6, 0, false⟩, ⟨137, 141, 4, 14, 5, 0, false⟩,
   ⟨141, 145, 4, 13, 5, 0, false⟩, ⟨145, 149, 4, 12, 5, 0, false⟩, ⟨149, 153, 4, 11, 5, 0, false⟩,
   ⟨153, 157, 4, 10, 5, 0, false⟩, ⟨157, 165, 4, 9, 6, 1, false⟩, ⟨165, 173, 4, 7, 6, 0, false⟩,
   ⟨173, 181, 4, 5, 5, 0, false⟩, ⟨362, 373, 8, 3, 3, 0, false⟩, ⟨373, 384, 8, 2, 2, 0, false⟩]
theorem pcp103_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 21 48 1 384 8 44 2 pcp103_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od21_s0_29 <|
  checkOddSegFast_nil (by decide)

theorem pcp103_od21_s0 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 21
        44 2 384 8) :=
  pcp103_oddSeg 21 44 2 (by decide) 384 8 (by decide)
    pcp103_od21_s0_boxes rfl pcp103_od21_s0_ok

theorem pcp103_od22_s0_0 :
    pcp103_odBoxOk 22
      ⟨46, 47, 2, 25, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_1 :
    pcp103_odBoxOk 22
      ⟨47, 48, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_2 :
    pcp103_odBoxOk 22
      ⟨48, 49, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_3 :
    pcp103_odBoxOk 22
      ⟨49, 50, 2, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_4 :
    pcp103_odBoxOk 22
      ⟨25, 26, 1, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_5 :
    pcp103_odBoxOk 22
      ⟨26, 27, 1, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_6 :
    pcp103_odBoxOk 22
      ⟨27, 28, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_7 :
    pcp103_odBoxOk 22
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_8 :
    pcp103_odBoxOk 22
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_9 :
    pcp103_odBoxOk 22
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_10 :
    pcp103_odBoxOk 22
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_11 :
    pcp103_odBoxOk 22
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_12 :
    pcp103_odBoxOk 22
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_13 :
    pcp103_odBoxOk 22
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_14 :
    pcp103_odBoxOk 22
      ⟨35, 37, 1, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_15 :
    pcp103_odBoxOk 22
      ⟨37, 39, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_16 :
    pcp103_odBoxOk 22
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_17 :
    pcp103_odBoxOk 22
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_18 :
    pcp103_odBoxOk 22
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_19 :
    pcp103_odBoxOk 22
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od22_s0_20 :
    pcp103_odBoxOk 22
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp103_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 8, 4, true⟩, ⟨47, 48, 2, 25, 8, 1, false⟩, ⟨48, 49, 2, 24, 6, 1, false⟩,
   ⟨49, 50, 2, 24, 5, 1, false⟩, ⟨25, 26, 1, 23, 7, 1, false⟩, ⟨26, 27, 1, 22, 6, 1, false⟩,
   ⟨27, 28, 1, 21, 7, 0, false⟩, ⟨28, 29, 1, 20, 6, 0, false⟩, ⟨29, 30, 1, 19, 5, 0, false⟩,
   ⟨30, 31, 1, 18, 5, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩,
   ⟨33, 34, 1, 15, 5, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 37, 1, 13, 7, 1, false⟩,
   ⟨37, 39, 1, 11, 7, 0, false⟩, ⟨39, 41, 1, 9, 6, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp103_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 22 48 1 96 2 46 2 pcp103_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od22_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp103_od22_s0 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 22
        46 2 96 2) :=
  pcp103_oddSeg 22 46 2 (by decide) 96 2 (by decide)
    pcp103_od22_s0_boxes rfl pcp103_od22_s0_ok

theorem pcp103_od23_s0_0 :
    pcp103_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_1 :
    pcp103_odBoxOk 23
      ⟨98, 99, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_2 :
    pcp103_odBoxOk 23
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_3 :
    pcp103_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_4 :
    pcp103_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_5 :
    pcp103_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_6 :
    pcp103_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_7 :
    pcp103_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_8 :
    pcp103_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_9 :
    pcp103_odBoxOk 23
      ⟨113, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_10 :
    pcp103_odBoxOk 23
      ⟨115, 117, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_11 :
    pcp103_odBoxOk 23
      ⟨117, 119, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_12 :
    pcp103_odBoxOk 23
      ⟨119, 121, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_13 :
    pcp103_odBoxOk 23
      ⟨121, 123, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_14 :
    pcp103_odBoxOk 23
      ⟨123, 127, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_15 :
    pcp103_odBoxOk 23
      ⟨127, 131, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_16 :
    pcp103_odBoxOk 23
      ⟨131, 135, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_17 :
    pcp103_odBoxOk 23
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_18 :
    pcp103_odBoxOk 23
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_19 :
    pcp103_odBoxOk 23
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_20 :
    pcp103_odBoxOk 23
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_21 :
    pcp103_odBoxOk 23
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_22 :
    pcp103_odBoxOk 23
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_23 :
    pcp103_odBoxOk 23
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_24 :
    pcp103_odBoxOk 23
      ⟨163, 171, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_25 :
    pcp103_odBoxOk 23
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_26 :
    pcp103_odBoxOk 23
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od23_s0_27 :
    pcp103_odBoxOk 23
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp103_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 7, 1, true⟩, ⟨98, 99, 4, 24, 5, 1, false⟩, ⟨99, 101, 4, 24, 7, 1, false⟩,
   ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩, ⟨105, 107, 4, 22, 6, 1, false⟩,
   ⟨107, 109, 4, 22, 6, 1, false⟩, ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩,
   ⟨113, 115, 4, 20, 6, 1, false⟩, ⟨115, 117, 4, 20, 5, 1, false⟩, ⟨117, 119, 4, 19, 5, 1, false⟩,
   ⟨119, 121, 4, 19, 5, 1, false⟩, ⟨121, 123, 4, 18, 5, 1, false⟩, ⟨123, 127, 4, 18, 7, 1, false⟩,
   ⟨127, 131, 4, 17, 6, 1, false⟩, ⟨131, 135, 4, 16, 6, 1, false⟩, ⟨135, 139, 4, 15, 7, 0, false⟩,
   ⟨139, 143, 4, 14, 6, 0, false⟩, ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩,
   ⟨151, 155, 4, 11, 5, 0, false⟩, ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩,
   ⟨163, 171, 4, 8, 7, 1, false⟩, ⟨171, 179, 4, 6, 6, 0, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩,
   ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp103_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 23 48 1 384 8 48 2 pcp103_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od23_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp103_od23_s0 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 23
        48 2 384 8) :=
  pcp103_oddSeg 23 48 2 (by decide) 384 8 (by decide)
    pcp103_od23_s0_boxes rfl pcp103_od23_s0_ok

theorem pcp103_od24_s0_0 :
    pcp103_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp103_od24_s0_1 :
    pcp103_odBoxOk 24
      ⟨51, 52, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od24_s0_2 :
    pcp103_odBoxOk 24
      ⟨52, 53, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od24_s0_3 :
    pcp103_odBoxOk 24
      ⟨53, 55, 2, 22, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od24_s0_4 :
    pcp103_odBoxOk 24
      ⟨55, 57, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od24_s0_5 :
    pcp103_odBoxOk 24
      ⟨57, 59, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od24_s0_6 :
    pcp103_odBoxOk 24
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od24_s0_7 :
    pcp103_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od24_s0_8 :
    pcp103_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od24_s0_9 :
    pcp103_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od24_s0_10 :
    pcp103_odBoxOk 24
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od24_s0_11 :
    pcp103_odBoxOk 24
      ⟨69, 73, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od24_s0_12 :
    pcp103_odBoxOk 24
      ⟨73, 77, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od24_s0_13 :
    pcp103_odBoxOk 24
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od24_s0_14 :
    pcp103_odBoxOk 24
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od24_s0_15 :
    pcp103_odBoxOk 24
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od24_s0_16 :
    pcp103_odBoxOk 24
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od24_s0_17 :
    pcp103_odBoxOk 24
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp103_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 7, 4, true⟩, ⟨51, 52, 2, 23, 7, 1, false⟩, ⟨52, 53, 2, 22, 5, 1, false⟩,
   ⟨53, 55, 2, 22, 8, 1, false⟩, ⟨55, 57, 2, 21, 6, 1, false⟩, ⟨57, 59, 2, 20, 7, 0, false⟩,
   ⟨59, 61, 2, 19, 6, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩,
   ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 73, 2, 14, 7, 1, false⟩,
   ⟨73, 77, 2, 12, 7, 0, false⟩, ⟨77, 81, 2, 10, 6, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩,
   ⟨85, 89, 2, 6, 5, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp103_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 24 48 1 192 4 50 2 pcp103_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od24_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp103_od24_s0 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 24
        50 2 192 4) :=
  pcp103_oddSeg 24 50 2 (by decide) 192 4 (by decide)
    pcp103_od24_s0_boxes rfl pcp103_od24_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
