/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP007Core

/-!
# Parent Even Continuum Chunk 13 for `[517/1000,5177/10000]x[559/400,2797/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp007_ev28_s0_0 :
    pcp007_evBoxOk 28
      ⟨116, 117, 4, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_1 :
    pcp007_evBoxOk 28
      ⟨117, 119, 4, 10, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_2 :
    pcp007_evBoxOk 28
      ⟨119, 121, 4, 10, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_3 :
    pcp007_evBoxOk 28
      ⟨121, 123, 4, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_4 :
    pcp007_evBoxOk 28
      ⟨123, 125, 4, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_5 :
    pcp007_evBoxOk 28
      ⟨125, 127, 4, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_6 :
    pcp007_evBoxOk 28
      ⟨127, 129, 4, 9, 4, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_7 :
    pcp007_evBoxOk 28
      ⟨129, 131, 4, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_8 :
    pcp007_evBoxOk 28
      ⟨131, 133, 4, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_9 :
    pcp007_evBoxOk 28
      ⟨133, 135, 4, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_10 :
    pcp007_evBoxOk 28
      ⟨135, 137, 4, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_11 :
    pcp007_evBoxOk 28
      ⟨137, 139, 4, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_12 :
    pcp007_evBoxOk 28
      ⟨139, 141, 4, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_13 :
    pcp007_evBoxOk 28
      ⟨141, 143, 4, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_14 :
    pcp007_evBoxOk 28
      ⟨143, 147, 4, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_15 :
    pcp007_evBoxOk 28
      ⟨147, 151, 4, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_16 :
    pcp007_evBoxOk 28
      ⟨151, 155, 4, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_17 :
    pcp007_evBoxOk 28
      ⟨155, 159, 4, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_18 :
    pcp007_evBoxOk 28
      ⟨159, 163, 4, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_19 :
    pcp007_evBoxOk 28
      ⟨163, 167, 4, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_20 :
    pcp007_evBoxOk 28
      ⟨167, 171, 4, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_21 :
    pcp007_evBoxOk 28
      ⟨171, 175, 4, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_22 :
    pcp007_evBoxOk 28
      ⟨175, 179, 4, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_23 :
    pcp007_evBoxOk 28
      ⟨179, 183, 4, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_24 :
    pcp007_evBoxOk 28
      ⟨183, 187, 4, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_25 :
    pcp007_evBoxOk 28
      ⟨374, 379, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev28_s0_26 :
    pcp007_evBoxOk 28
      ⟨379, 384, 8, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp007_ev28_s0_boxes : List EvenFastBox :=
  [⟨116, 117, 4, 10, 3, 1⟩, ⟨117, 119, 4, 10, 4, 1⟩, ⟨119, 121, 4, 10, 4, 1⟩,
   ⟨121, 123, 4, 9, 3, 1⟩, ⟨123, 125, 4, 9, 3, 1⟩, ⟨125, 127, 4, 9, 3, 1⟩, ⟨127, 129, 4, 9, 4, 0⟩,
   ⟨129, 131, 4, 8, 3, 0⟩, ⟨131, 133, 4, 8, 3, 0⟩, ⟨133, 135, 4, 8, 3, 0⟩, ⟨135, 137, 4, 8, 3, 0⟩,
   ⟨137, 139, 4, 7, 3, 0⟩, ⟨139, 141, 4, 7, 3, 0⟩, ⟨141, 143, 4, 7, 3, 0⟩, ⟨143, 147, 4, 7, 4, 1⟩,
   ⟨147, 151, 4, 6, 4, 1⟩, ⟨151, 155, 4, 6, 4, 1⟩, ⟨155, 159, 4, 5, 4, 1⟩, ⟨159, 163, 4, 5, 4, 1⟩,
   ⟨163, 167, 4, 4, 3, 1⟩, ⟨167, 171, 4, 4, 3, 1⟩, ⟨171, 175, 4, 3, 3, 1⟩, ⟨175, 179, 4, 3, 3, 1⟩,
   ⟨179, 183, 4, 2, 2, 1⟩, ⟨183, 187, 4, 2, 2, 1⟩, ⟨374, 379, 8, 1, 1, 0⟩, ⟨379, 384, 8, 1, 1, 0⟩]
theorem pcp007_ev28_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp007_m11 pcp007_m12 pcp007_m22
      pcp007_m11Col pcp007_m12Col pcp007_m22Col
      pcp007_hsI pcp007_hσI pcp007_heI
      28 48 1 384 8 116 4 pcp007_ev28_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev28_s0_26 <|
  checkEvenSegFast_nil (by decide)

theorem pcp007_ev28_s0 :
    OnRect 5170 5177 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 28
        116 4 384 8) :=
  pcp007_evenSeg 28 116 4 (by decide) 384 8 (by decide)
    pcp007_ev28_s0_boxes rfl pcp007_ev28_s0_ok

theorem pcp007_ev30_s0_0 :
    pcp007_evBoxOk 30
      ⟨62, 63, 2, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_1 :
    pcp007_evBoxOk 30
      ⟨63, 64, 2, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_2 :
    pcp007_evBoxOk 30
      ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_3 :
    pcp007_evBoxOk 30
      ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_4 :
    pcp007_evBoxOk 30
      ⟨66, 67, 2, 8, 4, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_5 :
    pcp007_evBoxOk 30
      ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_6 :
    pcp007_evBoxOk 30
      ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_7 :
    pcp007_evBoxOk 30
      ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_8 :
    pcp007_evBoxOk 30
      ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_9 :
    pcp007_evBoxOk 30
      ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_10 :
    pcp007_evBoxOk 30
      ⟨36, 37, 1, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_11 :
    pcp007_evBoxOk 30
      ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_12 :
    pcp007_evBoxOk 30
      ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_13 :
    pcp007_evBoxOk 30
      ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_14 :
    pcp007_evBoxOk 30
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_15 :
    pcp007_evBoxOk 30
      ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_16 :
    pcp007_evBoxOk 30
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_17 :
    pcp007_evBoxOk 30
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_18 :
    pcp007_evBoxOk 30
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_19 :
    pcp007_evBoxOk 30
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_20 :
    pcp007_evBoxOk 30
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev30_s0_21 :
    pcp007_evBoxOk 30
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp007_ev30_s0_boxes : List EvenFastBox :=
  [⟨62, 63, 2, 9, 4, 1⟩, ⟨63, 64, 2, 9, 4, 1⟩, ⟨64, 65, 2, 8, 3, 1⟩, ⟨65, 66, 2, 8, 3, 1⟩,
   ⟨66, 67, 2, 8, 4, 0⟩, ⟨67, 68, 2, 8, 3, 0⟩, ⟨68, 69, 2, 7, 3, 0⟩, ⟨69, 70, 2, 7, 3, 0⟩,
   ⟨70, 71, 2, 7, 3, 0⟩, ⟨71, 72, 2, 7, 3, 0⟩, ⟨36, 37, 1, 6, 4, 1⟩, ⟨37, 38, 1, 6, 4, 1⟩,
   ⟨38, 39, 1, 5, 4, 1⟩, ⟨39, 40, 1, 5, 3, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩, ⟨41, 42, 1, 4, 4, 0⟩,
   ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩,
   ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp007_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp007_m11 pcp007_m12 pcp007_m22
      pcp007_m11Col pcp007_m12Col pcp007_m22Col
      pcp007_hsI pcp007_hσI pcp007_heI
      30 48 1 48 1 62 2 pcp007_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev30_s0_21 <|
  checkEvenSegFast_nil (by decide)

theorem pcp007_ev30_s0 :
    OnRect 5170 5177 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 30
        62 2 48 1) :=
  pcp007_evenSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp007_ev30_s0_boxes rfl pcp007_ev30_s0_ok

theorem pcp007_ev32_s0_0 :
    pcp007_evBoxOk 32
      ⟨66, 67, 2, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev32_s0_1 :
    pcp007_evBoxOk 32
      ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev32_s0_2 :
    pcp007_evBoxOk 32
      ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev32_s0_3 :
    pcp007_evBoxOk 32
      ⟨69, 70, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev32_s0_4 :
    pcp007_evBoxOk 32
      ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev32_s0_5 :
    pcp007_evBoxOk 32
      ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev32_s0_6 :
    pcp007_evBoxOk 32
      ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev32_s0_7 :
    pcp007_evBoxOk 32
      ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev32_s0_8 :
    pcp007_evBoxOk 32
      ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev32_s0_9 :
    pcp007_evBoxOk 32
      ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev32_s0_10 :
    pcp007_evBoxOk 32
      ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev32_s0_11 :
    pcp007_evBoxOk 32
      ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev32_s0_12 :
    pcp007_evBoxOk 32
      ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev32_s0_13 :
    pcp007_evBoxOk 32
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev32_s0_14 :
    pcp007_evBoxOk 32
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev32_s0_15 :
    pcp007_evBoxOk 32
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev32_s0_16 :
    pcp007_evBoxOk 32
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev32_s0_17 :
    pcp007_evBoxOk 32
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev32_s0_18 :
    pcp007_evBoxOk 32
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp007_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 4, 1⟩, ⟨67, 68, 2, 8, 3, 1⟩, ⟨68, 69, 2, 7, 3, 1⟩, ⟨69, 70, 2, 7, 4, 0⟩,
   ⟨70, 71, 2, 7, 3, 0⟩, ⟨71, 72, 2, 7, 3, 0⟩, ⟨72, 73, 2, 6, 3, 0⟩, ⟨73, 74, 2, 6, 3, 0⟩,
   ⟨37, 38, 1, 6, 4, 1⟩, ⟨38, 39, 1, 5, 4, 1⟩, ⟨39, 40, 1, 5, 4, 1⟩, ⟨40, 41, 1, 4, 4, 0⟩,
   ⟨41, 42, 1, 4, 4, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp007_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp007_m11 pcp007_m12 pcp007_m22
      pcp007_m11Col pcp007_m12Col pcp007_m22Col
      pcp007_hsI pcp007_hσI pcp007_heI
      32 48 1 48 1 66 2 pcp007_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev32_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev32_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev32_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev32_s0_18 <|
  checkEvenSegFast_nil (by decide)

theorem pcp007_ev32_s0 :
    OnRect 5170 5177 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 32
        66 2 48 1) :=
  pcp007_evenSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp007_ev32_s0_boxes rfl pcp007_ev32_s0_ok

theorem pcp007_ev34_s0_0 :
    pcp007_evBoxOk 34
      ⟨70, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev34_s0_1 :
    pcp007_evBoxOk 34
      ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev34_s0_2 :
    pcp007_evBoxOk 34
      ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev34_s0_3 :
    pcp007_evBoxOk 34
      ⟨73, 74, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev34_s0_4 :
    pcp007_evBoxOk 34
      ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev34_s0_5 :
    pcp007_evBoxOk 34
      ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev34_s0_6 :
    pcp007_evBoxOk 34
      ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev34_s0_7 :
    pcp007_evBoxOk 34
      ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev34_s0_8 :
    pcp007_evBoxOk 34
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev34_s0_9 :
    pcp007_evBoxOk 34
      ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev34_s0_10 :
    pcp007_evBoxOk 34
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev34_s0_11 :
    pcp007_evBoxOk 34
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev34_s0_12 :
    pcp007_evBoxOk 34
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev34_s0_13 :
    pcp007_evBoxOk 34
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev34_s0_14 :
    pcp007_evBoxOk 34
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev34_s0_15 :
    pcp007_evBoxOk 34
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp007_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 4, 1⟩, ⟨71, 72, 2, 7, 3, 1⟩, ⟨72, 73, 2, 6, 3, 1⟩, ⟨73, 74, 2, 6, 4, 0⟩,
   ⟨74, 75, 2, 6, 3, 0⟩, ⟨75, 76, 2, 6, 3, 0⟩, ⟨38, 39, 1, 5, 4, 1⟩, ⟨39, 40, 1, 5, 4, 1⟩,
   ⟨40, 41, 1, 4, 3, 1⟩, ⟨41, 42, 1, 4, 4, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩,
   ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp007_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp007_m11 pcp007_m12 pcp007_m22
      pcp007_m11Col pcp007_m12Col pcp007_m22Col
      pcp007_hsI pcp007_hσI pcp007_heI
      34 48 1 48 1 70 2 pcp007_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev34_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev34_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev34_s0_15 <|
  checkEvenSegFast_nil (by decide)

theorem pcp007_ev34_s0 :
    OnRect 5170 5177 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 34
        70 2 48 1) :=
  pcp007_evenSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp007_ev34_s0_boxes rfl pcp007_ev34_s0_ok

theorem pcp007_ev36_s0_0 :
    pcp007_evBoxOk 36
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev36_s0_1 :
    pcp007_evBoxOk 36
      ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev36_s0_2 :
    pcp007_evBoxOk 36
      ⟨76, 77, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev36_s0_3 :
    pcp007_evBoxOk 36
      ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev36_s0_4 :
    pcp007_evBoxOk 36
      ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev36_s0_5 :
    pcp007_evBoxOk 36
      ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev36_s0_6 :
    pcp007_evBoxOk 36
      ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev36_s0_7 :
    pcp007_evBoxOk 36
      ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev36_s0_8 :
    pcp007_evBoxOk 36
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev36_s0_9 :
    pcp007_evBoxOk 36
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev36_s0_10 :
    pcp007_evBoxOk 36
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev36_s0_11 :
    pcp007_evBoxOk 36
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev36_s0_12 :
    pcp007_evBoxOk 36
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev36_s0_13 :
    pcp007_evBoxOk 36
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp007_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 1⟩, ⟨76, 77, 2, 5, 4, 0⟩, ⟨77, 78, 2, 5, 3, 0⟩,
   ⟨78, 79, 2, 5, 3, 0⟩, ⟨79, 81, 2, 5, 4, 1⟩, ⟨81, 83, 2, 4, 4, 1⟩, ⟨83, 85, 2, 4, 4, 0⟩,
   ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩,
   ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp007_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp007_m11 pcp007_m12 pcp007_m22
      pcp007_m11Col pcp007_m12Col pcp007_m22Col
      pcp007_hsI pcp007_hσI pcp007_heI
      36 48 1 192 4 74 2 pcp007_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev36_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev36_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev36_s0_13 <|
  checkEvenSegFast_nil (by decide)

theorem pcp007_ev36_s0 :
    OnRect 5170 5177 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 36
        74 2 192 4) :=
  pcp007_evenSeg 36 74 2 (by decide) 192 4 (by decide)
    pcp007_ev36_s0_boxes rfl pcp007_ev36_s0_ok

theorem pcp007_ev38_s0_0 :
    pcp007_evBoxOk 38
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev38_s0_1 :
    pcp007_evBoxOk 38
      ⟨79, 80, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev38_s0_2 :
    pcp007_evBoxOk 38
      ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev38_s0_3 :
    pcp007_evBoxOk 38
      ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev38_s0_4 :
    pcp007_evBoxOk 38
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev38_s0_5 :
    pcp007_evBoxOk 38
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev38_s0_6 :
    pcp007_evBoxOk 38
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev38_s0_7 :
    pcp007_evBoxOk 38
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev38_s0_8 :
    pcp007_evBoxOk 38
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev38_s0_9 :
    pcp007_evBoxOk 38
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev38_s0_10 :
    pcp007_evBoxOk 38
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp007_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 80, 2, 5, 4, 0⟩, ⟨80, 81, 2, 4, 3, 0⟩, ⟨81, 82, 2, 4, 3, 0⟩,
   ⟨41, 42, 1, 4, 4, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp007_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp007_m11 pcp007_m12 pcp007_m22
      pcp007_m11Col pcp007_m12Col pcp007_m22Col
      pcp007_hsI pcp007_hσI pcp007_heI
      38 48 1 48 1 78 2 pcp007_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev38_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev38_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev38_s0_10 <|
  checkEvenSegFast_nil (by decide)

theorem pcp007_ev38_s0 :
    OnRect 5170 5177 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 38
        78 2 48 1) :=
  pcp007_evenSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp007_ev38_s0_boxes rfl pcp007_ev38_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
