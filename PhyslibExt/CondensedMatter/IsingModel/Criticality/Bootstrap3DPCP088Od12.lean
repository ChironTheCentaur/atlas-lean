/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP088Core

/-!
# Parent Odd Continuum Chunk 12 for `[1027/2000,103/200]x[4311/3200,4329/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp088_od15_s0_0 :
    pcp088_odBoxOk 15
      ⟨32, 33, 2, 32, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_1 :
    pcp088_odBoxOk 15
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_2 :
    pcp088_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_3 :
    pcp088_odBoxOk 15
      ⟨34, 35, 2, 31, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_4 :
    pcp088_odBoxOk 15
      ⟨35, 36, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_5 :
    pcp088_odBoxOk 15
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_6 :
    pcp088_odBoxOk 15
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_7 :
    pcp088_odBoxOk 15
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_8 :
    pcp088_odBoxOk 15
      ⟨39, 40, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_9 :
    pcp088_odBoxOk 15
      ⟨40, 41, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_10 :
    pcp088_odBoxOk 15
      ⟨41, 42, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_11 :
    pcp088_odBoxOk 15
      ⟨21, 22, 1, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_12 :
    pcp088_odBoxOk 15
      ⟨22, 23, 1, 26, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_13 :
    pcp088_odBoxOk 15
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_14 :
    pcp088_odBoxOk 15
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_15 :
    pcp088_odBoxOk 15
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_16 :
    pcp088_odBoxOk 15
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_17 :
    pcp088_odBoxOk 15
      ⟨27, 29, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_18 :
    pcp088_odBoxOk 15
      ⟨29, 31, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_19 :
    pcp088_odBoxOk 15
      ⟨31, 33, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_20 :
    pcp088_odBoxOk 15
      ⟨33, 35, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_21 :
    pcp088_odBoxOk 15
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_22 :
    pcp088_odBoxOk 15
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_23 :
    pcp088_odBoxOk 15
      ⟨39, 43, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_24 :
    pcp088_odBoxOk 15
      ⟨43, 47, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od15_s0_25 :
    pcp088_odBoxOk 15
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp088_od15_s0_boxes : List OddFastBox :=
  [⟨32, 33, 2, 32, 8, 4, true⟩, ⟨66, 67, 4, 32, 6, 1, false⟩, ⟨67, 68, 4, 32, 6, 1, false⟩,
   ⟨34, 35, 2, 31, 8, 1, false⟩, ⟨35, 36, 2, 31, 7, 1, false⟩, ⟨36, 37, 2, 30, 7, 1, false⟩,
   ⟨37, 38, 2, 30, 6, 1, false⟩, ⟨38, 39, 2, 29, 6, 1, false⟩, ⟨39, 40, 2, 29, 6, 1, false⟩,
   ⟨40, 41, 2, 28, 6, 1, false⟩, ⟨41, 42, 2, 28, 6, 1, false⟩, ⟨21, 22, 1, 27, 7, 1, false⟩,
   ⟨22, 23, 1, 26, 10, 0, false⟩, ⟨23, 24, 1, 25, 6, 0, false⟩, ⟨24, 25, 1, 24, 6, 0, false⟩,
   ⟨25, 26, 1, 23, 5, 0, false⟩, ⟨26, 27, 1, 22, 5, 0, false⟩, ⟨27, 29, 1, 21, 7, 0, false⟩,
   ⟨29, 31, 1, 19, 6, 0, false⟩, ⟨31, 33, 1, 17, 6, 0, false⟩, ⟨33, 35, 1, 15, 5, 0, false⟩,
   ⟨35, 37, 1, 13, 5, 0, false⟩, ⟨37, 39, 1, 11, 5, 0, false⟩, ⟨39, 43, 1, 9, 6, 0, false⟩,
   ⟨43, 47, 1, 5, 4, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp088_od15_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp088_pPos pcp088_pNeg pcp088_pPosCol pcp088_pNegCol
      8216 8240 21555 21645 16000 15 48 1 48 1 32 2 pcp088_od15_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od15_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp088_od15_s0 :
    OnRect 8216 8240 21555 21645 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp088_alpha 48 1 15
        32 2 48 1) :=
  pcp088_oddSeg 15 32 2 (by decide) 48 1 (by decide)
    pcp088_od15_s0_boxes rfl pcp088_od15_s0_ok

theorem pcp088_od16_s0_0 :
    pcp088_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_1 :
    pcp088_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_2 :
    pcp088_odBoxOk 16
      ⟨70, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_3 :
    pcp088_odBoxOk 16
      ⟨71, 73, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_4 :
    pcp088_odBoxOk 16
      ⟨73, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_5 :
    pcp088_odBoxOk 16
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_6 :
    pcp088_odBoxOk 16
      ⟨77, 79, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_7 :
    pcp088_odBoxOk 16
      ⟨79, 81, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_8 :
    pcp088_odBoxOk 16
      ⟨81, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_9 :
    pcp088_odBoxOk 16
      ⟨83, 85, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_10 :
    pcp088_odBoxOk 16
      ⟨85, 87, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_11 :
    pcp088_odBoxOk 16
      ⟨87, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_12 :
    pcp088_odBoxOk 16
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_13 :
    pcp088_odBoxOk 16
      ⟨91, 95, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_14 :
    pcp088_odBoxOk 16
      ⟨95, 99, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_15 :
    pcp088_odBoxOk 16
      ⟨99, 103, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_16 :
    pcp088_odBoxOk 16
      ⟨103, 107, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_17 :
    pcp088_odBoxOk 16
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_18 :
    pcp088_odBoxOk 16
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_19 :
    pcp088_odBoxOk 16
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_20 :
    pcp088_odBoxOk 16
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_21 :
    pcp088_odBoxOk 16
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_22 :
    pcp088_odBoxOk 16
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_23 :
    pcp088_odBoxOk 16
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_24 :
    pcp088_odBoxOk 16
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_25 :
    pcp088_odBoxOk 16
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_26 :
    pcp088_odBoxOk 16
      ⟨143, 151, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_27 :
    pcp088_odBoxOk 16
      ⟨151, 159, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_28 :
    pcp088_odBoxOk 16
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_29 :
    pcp088_odBoxOk 16
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_30 :
    pcp088_odBoxOk 16
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od16_s0_31 :
    pcp088_odBoxOk 16
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp088_od16_s0_boxes : List OddFastBox :=
  [⟨68, 69, 4, 31, 7, 1, true⟩, ⟨69, 70, 4, 31, 6, 1, true⟩, ⟨70, 71, 4, 31, 5, 1, false⟩,
   ⟨71, 73, 4, 31, 8, 1, false⟩, ⟨73, 75, 4, 30, 6, 1, false⟩, ⟨75, 77, 4, 30, 6, 1, false⟩,
   ⟨77, 79, 4, 29, 5, 1, false⟩, ⟨79, 81, 4, 29, 5, 1, false⟩, ⟨81, 83, 4, 28, 5, 1, false⟩,
   ⟨83, 85, 4, 28, 5, 1, false⟩, ⟨85, 87, 4, 27, 5, 1, false⟩, ⟨87, 89, 4, 27, 7, 0, false⟩,
   ⟨89, 91, 4, 26, 6, 0, false⟩, ⟨91, 95, 4, 26, 7, 1, false⟩, ⟨95, 99, 4, 25, 6, 1, false⟩,
   ⟨99, 103, 4, 24, 5, 1, false⟩, ⟨103, 107, 4, 23, 8, 0, false⟩, ⟨107, 111, 4, 22, 6, 0, false⟩,
   ⟨111, 115, 4, 21, 5, 0, false⟩, ⟨115, 119, 4, 20, 5, 0, false⟩, ⟨119, 123, 4, 19, 5, 0, false⟩,
   ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩, ⟨131, 135, 4, 16, 5, 0, false⟩,
   ⟨135, 139, 4, 15, 4, 0, false⟩, ⟨139, 143, 4, 14, 4, 0, false⟩, ⟨143, 151, 4, 13, 7, 1, false⟩,
   ⟨151, 159, 4, 11, 6, 0, false⟩, ⟨159, 167, 4, 9, 5, 0, false⟩, ⟨167, 175, 4, 7, 5, 0, false⟩,
   ⟨175, 183, 4, 5, 5, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp088_od16_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp088_pPos pcp088_pNeg pcp088_pPosCol pcp088_pNegCol
      8216 8240 21555 21645 16000 16 48 1 192 4 68 4 pcp088_od16_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od16_s0_31 <|
  checkOddSegFast_nil (by decide)

theorem pcp088_od16_s0 :
    OnRect 8216 8240 21555 21645 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp088_alpha 48 1 16
        68 4 192 4) :=
  pcp088_oddSeg 16 68 4 (by decide) 192 4 (by decide)
    pcp088_od16_s0_boxes rfl pcp088_od16_s0_ok

theorem pcp088_od17_s0_0 :
    pcp088_odBoxOk 17
      ⟨36, 37, 2, 30, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_1 :
    pcp088_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_2 :
    pcp088_odBoxOk 17
      ⟨75, 77, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_3 :
    pcp088_odBoxOk 17
      ⟨77, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_4 :
    pcp088_odBoxOk 17
      ⟨79, 81, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_5 :
    pcp088_odBoxOk 17
      ⟨81, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_6 :
    pcp088_odBoxOk 17
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_7 :
    pcp088_odBoxOk 17
      ⟨85, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_8 :
    pcp088_odBoxOk 17
      ⟨87, 89, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_9 :
    pcp088_odBoxOk 17
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_10 :
    pcp088_odBoxOk 17
      ⟨91, 95, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_11 :
    pcp088_odBoxOk 17
      ⟨95, 99, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_12 :
    pcp088_odBoxOk 17
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_13 :
    pcp088_odBoxOk 17
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_14 :
    pcp088_odBoxOk 17
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_15 :
    pcp088_odBoxOk 17
      ⟨111, 119, 4, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_16 :
    pcp088_odBoxOk 17
      ⟨119, 127, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_17 :
    pcp088_odBoxOk 17
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_18 :
    pcp088_odBoxOk 17
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_19 :
    pcp088_odBoxOk 17
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_20 :
    pcp088_odBoxOk 17
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_21 :
    pcp088_odBoxOk 17
      ⟨159, 175, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_22 :
    pcp088_odBoxOk 17
      ⟨175, 191, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od17_s0_23 :
    pcp088_odBoxOk 17
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp088_od17_s0_boxes : List OddFastBox :=
  [⟨36, 37, 2, 30, 8, 1, true⟩, ⟨74, 75, 4, 30, 6, 1, false⟩, ⟨75, 77, 4, 30, 8, 1, false⟩,
   ⟨77, 79, 4, 29, 6, 1, false⟩, ⟨79, 81, 4, 29, 6, 1, false⟩, ⟨81, 83, 4, 28, 6, 1, false⟩,
   ⟨83, 85, 4, 28, 6, 1, false⟩, ⟨85, 87, 4, 27, 6, 1, false⟩, ⟨87, 89, 4, 27, 6, 1, false⟩,
   ⟨89, 91, 4, 26, 6, 1, false⟩, ⟨91, 95, 4, 26, 7, 1, false⟩, ⟨95, 99, 4, 25, 6, 1, false⟩,
   ⟨99, 103, 4, 24, 6, 0, false⟩, ⟨103, 107, 4, 23, 6, 0, false⟩, ⟨107, 111, 4, 22, 5, 0, false⟩,
   ⟨111, 119, 4, 21, 8, 1, false⟩, ⟨119, 127, 4, 19, 6, 0, false⟩, ⟨127, 135, 4, 17, 6, 0, false⟩,
   ⟨135, 143, 4, 15, 5, 0, false⟩, ⟨143, 151, 4, 13, 5, 0, false⟩, ⟨151, 159, 4, 11, 5, 0, false⟩,
   ⟨159, 175, 4, 9, 7, 0, false⟩, ⟨175, 191, 4, 5, 5, 0, false⟩, ⟨191, 192, 4, 1, 1, 0, false⟩]
theorem pcp088_od17_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp088_pPos pcp088_pNeg pcp088_pPosCol pcp088_pNegCol
      8216 8240 21555 21645 16000 17 48 1 192 4 36 2 pcp088_od17_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od17_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp088_od17_s0 :
    OnRect 8216 8240 21555 21645 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp088_alpha 48 1 17
        36 2 192 4) :=
  pcp088_oddSeg 17 36 2 (by decide) 192 4 (by decide)
    pcp088_od17_s0_boxes rfl pcp088_od17_s0_ok

theorem pcp088_od18_s0_0 :
    pcp088_odBoxOk 18
      ⟨38, 39, 2, 29, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_1 :
    pcp088_odBoxOk 18
      ⟨78, 79, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_2 :
    pcp088_odBoxOk 18
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_3 :
    pcp088_odBoxOk 18
      ⟨81, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_4 :
    pcp088_odBoxOk 18
      ⟨83, 85, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_5 :
    pcp088_odBoxOk 18
      ⟨85, 87, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_6 :
    pcp088_odBoxOk 18
      ⟨87, 89, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_7 :
    pcp088_odBoxOk 18
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_8 :
    pcp088_odBoxOk 18
      ⟨91, 95, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_9 :
    pcp088_odBoxOk 18
      ⟨95, 99, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_10 :
    pcp088_odBoxOk 18
      ⟨99, 103, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_11 :
    pcp088_odBoxOk 18
      ⟨103, 107, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_12 :
    pcp088_odBoxOk 18
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_13 :
    pcp088_odBoxOk 18
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_14 :
    pcp088_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_15 :
    pcp088_odBoxOk 18
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_16 :
    pcp088_odBoxOk 18
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_17 :
    pcp088_odBoxOk 18
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_18 :
    pcp088_odBoxOk 18
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_19 :
    pcp088_odBoxOk 18
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_20 :
    pcp088_odBoxOk 18
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_21 :
    pcp088_odBoxOk 18
      ⟨143, 151, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_22 :
    pcp088_odBoxOk 18
      ⟨151, 159, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_23 :
    pcp088_odBoxOk 18
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_24 :
    pcp088_odBoxOk 18
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_25 :
    pcp088_odBoxOk 18
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od18_s0_26 :
    pcp088_odBoxOk 18
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp088_od18_s0_boxes : List OddFastBox :=
  [⟨38, 39, 2, 29, 8, 4, true⟩, ⟨78, 79, 4, 29, 5, 1, false⟩, ⟨79, 81, 4, 29, 7, 1, false⟩,
   ⟨81, 83, 4, 28, 5, 1, false⟩, ⟨83, 85, 4, 28, 5, 1, false⟩, ⟨85, 87, 4, 27, 5, 1, false⟩,
   ⟨87, 89, 4, 27, 5, 1, false⟩, ⟨89, 91, 4, 26, 6, 0, false⟩, ⟨91, 95, 4, 26, 7, 1, false⟩,
   ⟨95, 99, 4, 25, 6, 1, false⟩, ⟨99, 103, 4, 24, 5, 1, false⟩, ⟨103, 107, 4, 23, 7, 0, false⟩,
   ⟨107, 111, 4, 22, 6, 0, false⟩, ⟨111, 115, 4, 21, 5, 0, false⟩, ⟨115, 119, 4, 20, 5, 0, false⟩,
   ⟨119, 123, 4, 19, 5, 0, false⟩, ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩,
   ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 4, 0, false⟩,
   ⟨143, 151, 4, 13, 7, 1, false⟩, ⟨151, 159, 4, 11, 6, 0, false⟩, ⟨159, 167, 4, 9, 5, 0, false⟩,
   ⟨167, 175, 4, 7, 5, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp088_od18_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp088_pPos pcp088_pNeg pcp088_pPosCol pcp088_pNegCol
      8216 8240 21555 21645 16000 18 48 1 192 4 38 2 pcp088_od18_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od18_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp088_od18_s0 :
    OnRect 8216 8240 21555 21645 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp088_alpha 48 1 18
        38 2 192 4) :=
  pcp088_oddSeg 18 38 2 (by decide) 192 4 (by decide)
    pcp088_od18_s0_boxes rfl pcp088_od18_s0_ok

theorem pcp088_od19_s0_0 :
    pcp088_odBoxOk 19
      ⟨40, 41, 2, 28, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_1 :
    pcp088_odBoxOk 19
      ⟨82, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_2 :
    pcp088_odBoxOk 19
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_3 :
    pcp088_odBoxOk 19
      ⟨85, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_4 :
    pcp088_odBoxOk 19
      ⟨87, 89, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_5 :
    pcp088_odBoxOk 19
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_6 :
    pcp088_odBoxOk 19
      ⟨91, 93, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_7 :
    pcp088_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_8 :
    pcp088_odBoxOk 19
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_9 :
    pcp088_odBoxOk 19
      ⟨97, 101, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_10 :
    pcp088_odBoxOk 19
      ⟨101, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_11 :
    pcp088_odBoxOk 19
      ⟨105, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_12 :
    pcp088_odBoxOk 19
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_13 :
    pcp088_odBoxOk 19
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_14 :
    pcp088_odBoxOk 19
      ⟨117, 125, 4, 19, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_15 :
    pcp088_odBoxOk 19
      ⟨125, 133, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_16 :
    pcp088_odBoxOk 19
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_17 :
    pcp088_odBoxOk 19
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_18 :
    pcp088_odBoxOk 19
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_19 :
    pcp088_odBoxOk 19
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_20 :
    pcp088_odBoxOk 19
      ⟨165, 181, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od19_s0_21 :
    pcp088_odBoxOk 19
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp088_od19_s0_boxes : List OddFastBox :=
  [⟨40, 41, 2, 28, 7, 1, true⟩, ⟨82, 83, 4, 28, 5, 1, false⟩, ⟨83, 85, 4, 28, 6, 1, false⟩,
   ⟨85, 87, 4, 27, 6, 1, false⟩, ⟨87, 89, 4, 27, 6, 1, false⟩, ⟨89, 91, 4, 26, 6, 1, false⟩,
   ⟨91, 93, 4, 26, 6, 1, false⟩, ⟨93, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 6, 1, false⟩,
   ⟨97, 101, 4, 24, 8, 1, false⟩, ⟨101, 105, 4, 23, 6, 1, false⟩, ⟨105, 109, 4, 22, 7, 0, false⟩,
   ⟨109, 113, 4, 21, 6, 0, false⟩, ⟨113, 117, 4, 20, 6, 0, false⟩, ⟨117, 125, 4, 19, 8, 1, false⟩,
   ⟨125, 133, 4, 17, 6, 0, false⟩, ⟨133, 141, 4, 15, 6, 0, false⟩, ⟨141, 149, 4, 13, 5, 0, false⟩,
   ⟨149, 157, 4, 11, 5, 0, false⟩, ⟨157, 165, 4, 9, 5, 0, false⟩, ⟨165, 181, 4, 7, 6, 0, false⟩,
   ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp088_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp088_pPos pcp088_pNeg pcp088_pPosCol pcp088_pNegCol
      8216 8240 21555 21645 16000 19 48 1 192 4 40 2 pcp088_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od19_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp088_od19_s0 :
    OnRect 8216 8240 21555 21645 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp088_alpha 48 1 19
        40 2 192 4) :=
  pcp088_oddSeg 19 40 2 (by decide) 192 4 (by decide)
    pcp088_od19_s0_boxes rfl pcp088_od19_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
