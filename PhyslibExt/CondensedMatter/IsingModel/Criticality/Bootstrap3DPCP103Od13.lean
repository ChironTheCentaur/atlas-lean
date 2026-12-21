/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP103Core

/-!
# Parent Odd Continuum Chunk 13 for `[64/125,1027/2000]x[219/160,1101/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp103_od16_s0_0 :
    pcp103_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_1 :
    pcp103_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_2 :
    pcp103_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_3 :
    pcp103_odBoxOk 16
      ⟨71, 72, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_4 :
    pcp103_odBoxOk 16
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_5 :
    pcp103_odBoxOk 16
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_6 :
    pcp103_odBoxOk 16
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_7 :
    pcp103_odBoxOk 16
      ⟨39, 40, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_8 :
    pcp103_odBoxOk 16
      ⟨40, 41, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_9 :
    pcp103_odBoxOk 16
      ⟨41, 42, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_10 :
    pcp103_odBoxOk 16
      ⟨42, 43, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_11 :
    pcp103_odBoxOk 16
      ⟨43, 44, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_12 :
    pcp103_odBoxOk 16
      ⟨44, 45, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_13 :
    pcp103_odBoxOk 16
      ⟨45, 47, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_14 :
    pcp103_odBoxOk 16
      ⟨47, 49, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_15 :
    pcp103_odBoxOk 16
      ⟨49, 51, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_16 :
    pcp103_odBoxOk 16
      ⟨51, 53, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_17 :
    pcp103_odBoxOk 16
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_18 :
    pcp103_odBoxOk 16
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_19 :
    pcp103_odBoxOk 16
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_20 :
    pcp103_odBoxOk 16
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_21 :
    pcp103_odBoxOk 16
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_22 :
    pcp103_odBoxOk 16
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_23 :
    pcp103_odBoxOk 16
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_24 :
    pcp103_odBoxOk 16
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_25 :
    pcp103_odBoxOk 16
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_26 :
    pcp103_odBoxOk 16
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_27 :
    pcp103_odBoxOk 16
      ⟨73, 77, 2, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_28 :
    pcp103_odBoxOk 16
      ⟨77, 81, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_29 :
    pcp103_odBoxOk 16
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_30 :
    pcp103_odBoxOk 16
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_31 :
    pcp103_odBoxOk 16
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od16_s0_32 :
    pcp103_odBoxOk 16
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp103_od16_s0_boxes : List OddFastBox :=
  [⟨68, 69, 4, 31, 7, 1, true⟩, ⟨69, 70, 4, 31, 6, 1, true⟩, ⟨70, 71, 4, 31, 6, 1, false⟩,
   ⟨71, 72, 4, 31, 5, 1, false⟩, ⟨36, 37, 2, 30, 7, 1, false⟩, ⟨37, 38, 2, 30, 6, 1, false⟩,
   ⟨38, 39, 2, 29, 6, 1, false⟩, ⟨39, 40, 2, 29, 5, 1, false⟩, ⟨40, 41, 2, 28, 5, 1, false⟩,
   ⟨41, 42, 2, 28, 5, 1, false⟩, ⟨42, 43, 2, 27, 5, 1, false⟩, ⟨43, 44, 2, 27, 5, 1, false⟩,
   ⟨44, 45, 2, 26, 5, 1, false⟩, ⟨45, 47, 2, 26, 7, 1, false⟩, ⟨47, 49, 2, 25, 6, 1, false⟩,
   ⟨49, 51, 2, 24, 6, 1, false⟩, ⟨51, 53, 2, 23, 5, 1, false⟩, ⟨53, 55, 2, 22, 7, 0, false⟩,
   ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩,
   ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 4, 0, false⟩,
   ⟨73, 77, 2, 12, 7, 1, false⟩, ⟨77, 81, 2, 10, 7, 0, false⟩, ⟨81, 85, 2, 8, 6, 0, false⟩,
   ⟨85, 89, 2, 6, 5, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp103_od16_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 16 48 1 192 4 68 4 pcp103_od16_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od16_s0_32 <|
  checkOddSegFast_nil (by decide)

theorem pcp103_od16_s0 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 16
        68 4 192 4) :=
  pcp103_oddSeg 16 68 4 (by decide) 192 4 (by decide)
    pcp103_od16_s0_boxes rfl pcp103_od16_s0_ok

theorem pcp103_od17_s0_0 :
    pcp103_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_1 :
    pcp103_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_2 :
    pcp103_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_3 :
    pcp103_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_4 :
    pcp103_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_5 :
    pcp103_odBoxOk 17
      ⟨77, 79, 4, 29, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_6 :
    pcp103_odBoxOk 17
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_7 :
    pcp103_odBoxOk 17
      ⟨81, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_8 :
    pcp103_odBoxOk 17
      ⟨83, 85, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_9 :
    pcp103_odBoxOk 17
      ⟨85, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_10 :
    pcp103_odBoxOk 17
      ⟨87, 89, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_11 :
    pcp103_odBoxOk 17
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_12 :
    pcp103_odBoxOk 17
      ⟨91, 93, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_13 :
    pcp103_odBoxOk 17
      ⟨93, 95, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_14 :
    pcp103_odBoxOk 17
      ⟨95, 97, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_15 :
    pcp103_odBoxOk 17
      ⟨97, 99, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_16 :
    pcp103_odBoxOk 17
      ⟨99, 101, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_17 :
    pcp103_odBoxOk 17
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_18 :
    pcp103_odBoxOk 17
      ⟨103, 107, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_19 :
    pcp103_odBoxOk 17
      ⟨107, 111, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_20 :
    pcp103_odBoxOk 17
      ⟨111, 115, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_21 :
    pcp103_odBoxOk 17
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_22 :
    pcp103_odBoxOk 17
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_23 :
    pcp103_odBoxOk 17
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_24 :
    pcp103_odBoxOk 17
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_25 :
    pcp103_odBoxOk 17
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_26 :
    pcp103_odBoxOk 17
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_27 :
    pcp103_odBoxOk 17
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_28 :
    pcp103_odBoxOk 17
      ⟨143, 151, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_29 :
    pcp103_odBoxOk 17
      ⟨151, 159, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_30 :
    pcp103_odBoxOk 17
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_31 :
    pcp103_odBoxOk 17
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_32 :
    pcp103_odBoxOk 17
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od17_s0_33 :
    pcp103_odBoxOk 17
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp103_od17_s0_boxes : List OddFastBox :=
  [⟨72, 73, 4, 30, 6, 1, true⟩, ⟨73, 74, 4, 30, 6, 1, true⟩, ⟨74, 75, 4, 30, 6, 1, false⟩,
   ⟨75, 76, 4, 30, 6, 1, false⟩, ⟨76, 77, 4, 29, 6, 1, false⟩, ⟨77, 79, 4, 29, 9, 1, false⟩,
   ⟨79, 81, 4, 29, 7, 1, false⟩, ⟨81, 83, 4, 28, 7, 1, false⟩, ⟨83, 85, 4, 28, 7, 1, false⟩,
   ⟨85, 87, 4, 27, 6, 1, false⟩, ⟨87, 89, 4, 27, 6, 1, false⟩, ⟨89, 91, 4, 26, 6, 1, false⟩,
   ⟨91, 93, 4, 26, 6, 1, false⟩, ⟨93, 95, 4, 25, 5, 1, false⟩, ⟨95, 97, 4, 25, 5, 1, false⟩,
   ⟨97, 99, 4, 24, 5, 1, false⟩, ⟨99, 101, 4, 24, 5, 1, false⟩, ⟨101, 103, 4, 23, 6, 0, false⟩,
   ⟨103, 107, 4, 23, 7, 1, false⟩, ⟨107, 111, 4, 22, 6, 1, false⟩, ⟨111, 115, 4, 21, 7, 0, false⟩,
   ⟨115, 119, 4, 20, 6, 0, false⟩, ⟨119, 123, 4, 19, 6, 0, false⟩, ⟨123, 127, 4, 18, 5, 0, false⟩,
   ⟨127, 131, 4, 17, 5, 0, false⟩, ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩,
   ⟨139, 143, 4, 14, 4, 0, false⟩, ⟨143, 151, 4, 13, 7, 1, false⟩, ⟨151, 159, 4, 11, 6, 0, false⟩,
   ⟨159, 167, 4, 9, 5, 0, false⟩, ⟨167, 175, 4, 7, 5, 0, false⟩, ⟨175, 183, 4, 5, 4, 0, false⟩,
   ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp103_od17_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 17 48 1 192 4 72 4 pcp103_od17_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od17_s0_33 <|
  checkOddSegFast_nil (by decide)

theorem pcp103_od17_s0 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 17
        72 4 192 4) :=
  pcp103_oddSeg 17 72 4 (by decide) 192 4 (by decide)
    pcp103_od17_s0_boxes rfl pcp103_od17_s0_ok

theorem pcp103_od18_s0_0 :
    pcp103_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_1 :
    pcp103_odBoxOk 18
      ⟨77, 79, 4, 29, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_2 :
    pcp103_odBoxOk 18
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_3 :
    pcp103_odBoxOk 18
      ⟨81, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_4 :
    pcp103_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_5 :
    pcp103_odBoxOk 18
      ⟨85, 87, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_6 :
    pcp103_odBoxOk 18
      ⟨87, 89, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_7 :
    pcp103_odBoxOk 18
      ⟨89, 91, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_8 :
    pcp103_odBoxOk 18
      ⟨91, 95, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_9 :
    pcp103_odBoxOk 18
      ⟨95, 99, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_10 :
    pcp103_odBoxOk 18
      ⟨99, 103, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_11 :
    pcp103_odBoxOk 18
      ⟨103, 107, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_12 :
    pcp103_odBoxOk 18
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_13 :
    pcp103_odBoxOk 18
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_14 :
    pcp103_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_15 :
    pcp103_odBoxOk 18
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_16 :
    pcp103_odBoxOk 18
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_17 :
    pcp103_odBoxOk 18
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_18 :
    pcp103_odBoxOk 18
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_19 :
    pcp103_odBoxOk 18
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_20 :
    pcp103_odBoxOk 18
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_21 :
    pcp103_odBoxOk 18
      ⟨143, 151, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_22 :
    pcp103_odBoxOk 18
      ⟨151, 159, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_23 :
    pcp103_odBoxOk 18
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_24 :
    pcp103_odBoxOk 18
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_25 :
    pcp103_odBoxOk 18
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od18_s0_26 :
    pcp103_odBoxOk 18
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp103_od18_s0_boxes : List OddFastBox :=
  [⟨76, 77, 4, 29, 7, 1, true⟩, ⟨77, 79, 4, 29, 8, 4, true⟩, ⟨79, 81, 4, 29, 7, 1, false⟩,
   ⟨81, 83, 4, 28, 6, 1, false⟩, ⟨83, 85, 4, 28, 6, 1, false⟩, ⟨85, 87, 4, 27, 5, 1, false⟩,
   ⟨87, 89, 4, 27, 5, 1, false⟩, ⟨89, 91, 4, 26, 5, 1, false⟩, ⟨91, 95, 4, 26, 7, 1, false⟩,
   ⟨95, 99, 4, 25, 6, 1, false⟩, ⟨99, 103, 4, 24, 6, 1, false⟩, ⟨103, 107, 4, 23, 5, 1, false⟩,
   ⟨107, 111, 4, 22, 6, 0, false⟩, ⟨111, 115, 4, 21, 6, 0, false⟩, ⟨115, 119, 4, 20, 5, 0, false⟩,
   ⟨119, 123, 4, 19, 5, 0, false⟩, ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩,
   ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩,
   ⟨143, 151, 4, 13, 7, 1, false⟩, ⟨151, 159, 4, 11, 8, 0, false⟩, ⟨159, 167, 4, 9, 6, 0, false⟩,
   ⟨167, 175, 4, 7, 5, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp103_od18_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 18 48 1 192 4 76 4 pcp103_od18_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od18_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp103_od18_s0 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 18
        76 4 192 4) :=
  pcp103_oddSeg 18 76 4 (by decide) 192 4 (by decide)
    pcp103_od18_s0_boxes rfl pcp103_od18_s0_ok

theorem pcp103_od19_s0_0 :
    pcp103_odBoxOk 19
      ⟨40, 41, 2, 28, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_1 :
    pcp103_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_2 :
    pcp103_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_3 :
    pcp103_odBoxOk 19
      ⟨42, 43, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_4 :
    pcp103_odBoxOk 19
      ⟨43, 44, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_5 :
    pcp103_odBoxOk 19
      ⟨44, 45, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_6 :
    pcp103_odBoxOk 19
      ⟨45, 46, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_7 :
    pcp103_odBoxOk 19
      ⟨46, 47, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_8 :
    pcp103_odBoxOk 19
      ⟨47, 48, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_9 :
    pcp103_odBoxOk 19
      ⟨48, 49, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_10 :
    pcp103_odBoxOk 19
      ⟨49, 50, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_11 :
    pcp103_odBoxOk 19
      ⟨50, 51, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_12 :
    pcp103_odBoxOk 19
      ⟨51, 52, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_13 :
    pcp103_odBoxOk 19
      ⟨52, 53, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_14 :
    pcp103_odBoxOk 19
      ⟨53, 54, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_15 :
    pcp103_odBoxOk 19
      ⟨54, 55, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_16 :
    pcp103_odBoxOk 19
      ⟨55, 57, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_17 :
    pcp103_odBoxOk 19
      ⟨57, 59, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_18 :
    pcp103_odBoxOk 19
      ⟨59, 61, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_19 :
    pcp103_odBoxOk 19
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_20 :
    pcp103_odBoxOk 19
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_21 :
    pcp103_odBoxOk 19
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_22 :
    pcp103_odBoxOk 19
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_23 :
    pcp103_odBoxOk 19
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_24 :
    pcp103_odBoxOk 19
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_25 :
    pcp103_odBoxOk 19
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_26 :
    pcp103_odBoxOk 19
      ⟨75, 79, 2, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_27 :
    pcp103_odBoxOk 19
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_28 :
    pcp103_odBoxOk 19
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_29 :
    pcp103_odBoxOk 19
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od19_s0_30 :
    pcp103_odBoxOk 19
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp103_od19_s0_boxes : List OddFastBox :=
  [⟨40, 41, 2, 28, 8, 1, true⟩, ⟨82, 83, 4, 28, 6, 1, false⟩, ⟨83, 84, 4, 28, 6, 1, false⟩,
   ⟨42, 43, 2, 27, 7, 1, false⟩, ⟨43, 44, 2, 27, 7, 1, false⟩, ⟨44, 45, 2, 26, 6, 1, false⟩,
   ⟨45, 46, 2, 26, 6, 1, false⟩, ⟨46, 47, 2, 25, 6, 1, false⟩, ⟨47, 48, 2, 25, 6, 1, false⟩,
   ⟨48, 49, 2, 24, 6, 1, false⟩, ⟨49, 50, 2, 24, 6, 1, false⟩, ⟨50, 51, 2, 23, 5, 1, false⟩,
   ⟨51, 52, 2, 23, 5, 1, false⟩, ⟨52, 53, 2, 22, 5, 1, false⟩, ⟨53, 54, 2, 22, 5, 1, false⟩,
   ⟨54, 55, 2, 21, 7, 0, false⟩, ⟨55, 57, 2, 21, 7, 1, false⟩, ⟨57, 59, 2, 20, 6, 1, false⟩,
   ⟨59, 61, 2, 19, 6, 1, false⟩, ⟨61, 63, 2, 18, 6, 0, false⟩, ⟨63, 65, 2, 17, 6, 0, false⟩,
   ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩,
   ⟨71, 73, 2, 13, 5, 0, false⟩, ⟨73, 75, 2, 12, 5, 0, false⟩, ⟨75, 79, 2, 11, 7, 1, false⟩,
   ⟨79, 83, 2, 9, 6, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩,
   ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp103_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 19 48 1 96 2 40 2 pcp103_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od19_s0_30 <|
  checkOddSegFast_nil (by decide)

theorem pcp103_od19_s0 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 19
        40 2 96 2) :=
  pcp103_oddSeg 19 40 2 (by decide) 96 2 (by decide)
    pcp103_od19_s0_boxes rfl pcp103_od19_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
