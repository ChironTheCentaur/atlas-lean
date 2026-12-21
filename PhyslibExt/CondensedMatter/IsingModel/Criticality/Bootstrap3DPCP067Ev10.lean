/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP067Core

/-!
# Parent Even Continuum Chunk 10 for `[517/1000,324/625]x[2481/2000,2499/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp067_ev24_s0_0 :
    pcp067_evBoxOk 24
      ⟨25, 26, 1, 12, 4, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_1 :
    pcp067_evBoxOk 24
      ⟨26, 27, 1, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_2 :
    pcp067_evBoxOk 24
      ⟨27, 28, 1, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_3 :
    pcp067_evBoxOk 24
      ⟨28, 29, 1, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_4 :
    pcp067_evBoxOk 24
      ⟨29, 30, 1, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_5 :
    pcp067_evBoxOk 24
      ⟨30, 31, 1, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_6 :
    pcp067_evBoxOk 24
      ⟨31, 32, 1, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_7 :
    pcp067_evBoxOk 24
      ⟨32, 33, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_8 :
    pcp067_evBoxOk 24
      ⟨33, 34, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_9 :
    pcp067_evBoxOk 24
      ⟨34, 35, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_10 :
    pcp067_evBoxOk 24
      ⟨35, 36, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_11 :
    pcp067_evBoxOk 24
      ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_12 :
    pcp067_evBoxOk 24
      ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_13 :
    pcp067_evBoxOk 24
      ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_14 :
    pcp067_evBoxOk 24
      ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_15 :
    pcp067_evBoxOk 24
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_16 :
    pcp067_evBoxOk 24
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_17 :
    pcp067_evBoxOk 24
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_18 :
    pcp067_evBoxOk 24
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_19 :
    pcp067_evBoxOk 24
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_20 :
    pcp067_evBoxOk 24
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev24_s0_21 :
    pcp067_evBoxOk 24
      ⟨46, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp067_ev24_s0_boxes : List EvenFastBox :=
  [⟨25, 26, 1, 12, 4, 1⟩, ⟨26, 27, 1, 11, 3, 1⟩, ⟨27, 28, 1, 11, 3, 1⟩, ⟨28, 29, 1, 10, 3, 1⟩,
   ⟨29, 30, 1, 10, 3, 1⟩, ⟨30, 31, 1, 9, 3, 1⟩, ⟨31, 32, 1, 9, 3, 1⟩, ⟨32, 33, 1, 8, 3, 1⟩,
   ⟨33, 34, 1, 8, 3, 1⟩, ⟨34, 35, 1, 7, 3, 1⟩, ⟨35, 36, 1, 7, 3, 1⟩, ⟨36, 37, 1, 6, 3, 1⟩,
   ⟨37, 38, 1, 6, 3, 1⟩, ⟨38, 39, 1, 5, 3, 1⟩, ⟨39, 40, 1, 5, 3, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩,
   ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩,
   ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 48, 1, 1, 1, 1⟩]
theorem pcp067_ev24_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp067_m11 pcp067_m12 pcp067_m22
      pcp067_m11Col pcp067_m12Col pcp067_m22Col
      pcp067_hsI pcp067_hσI pcp067_heI
      24 48 1 48 1 25 1 pcp067_ev24_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev24_s0_21 <|
  checkEvenSegFast_nil (by decide)

theorem pcp067_ev24_s0 :
    OnRect 5170 5184 12405 12495 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp067_alpha 48 1 24
        25 1 48 1) :=
  pcp067_evenSeg 24 25 1 (by decide) 48 1 (by decide)
    pcp067_ev24_s0_boxes rfl pcp067_ev24_s0_ok

theorem pcp067_ev26_s0_0 :
    pcp067_evBoxOk 26
      ⟨27, 28, 1, 11, 4, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_1 :
    pcp067_evBoxOk 26
      ⟨28, 29, 1, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_2 :
    pcp067_evBoxOk 26
      ⟨29, 30, 1, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_3 :
    pcp067_evBoxOk 26
      ⟨30, 31, 1, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_4 :
    pcp067_evBoxOk 26
      ⟨31, 32, 1, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_5 :
    pcp067_evBoxOk 26
      ⟨32, 33, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_6 :
    pcp067_evBoxOk 26
      ⟨33, 34, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_7 :
    pcp067_evBoxOk 26
      ⟨34, 35, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_8 :
    pcp067_evBoxOk 26
      ⟨35, 36, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_9 :
    pcp067_evBoxOk 26
      ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_10 :
    pcp067_evBoxOk 26
      ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_11 :
    pcp067_evBoxOk 26
      ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_12 :
    pcp067_evBoxOk 26
      ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_13 :
    pcp067_evBoxOk 26
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_14 :
    pcp067_evBoxOk 26
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_15 :
    pcp067_evBoxOk 26
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_16 :
    pcp067_evBoxOk 26
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_17 :
    pcp067_evBoxOk 26
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_18 :
    pcp067_evBoxOk 26
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_19 :
    pcp067_evBoxOk 26
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev26_s0_20 :
    pcp067_evBoxOk 26
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp067_ev26_s0_boxes : List EvenFastBox :=
  [⟨27, 28, 1, 11, 4, 1⟩, ⟨28, 29, 1, 10, 3, 1⟩, ⟨29, 30, 1, 10, 3, 1⟩, ⟨30, 31, 1, 9, 3, 1⟩,
   ⟨31, 32, 1, 9, 3, 1⟩, ⟨32, 33, 1, 8, 3, 1⟩, ⟨33, 34, 1, 8, 3, 1⟩, ⟨34, 35, 1, 7, 3, 1⟩,
   ⟨35, 36, 1, 7, 3, 1⟩, ⟨36, 37, 1, 6, 3, 1⟩, ⟨37, 38, 1, 6, 3, 1⟩, ⟨38, 39, 1, 5, 3, 1⟩,
   ⟨39, 40, 1, 5, 3, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩, ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩,
   ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩,
   ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp067_ev26_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp067_m11 pcp067_m12 pcp067_m22
      pcp067_m11Col pcp067_m12Col pcp067_m22Col
      pcp067_hsI pcp067_hσI pcp067_heI
      26 48 1 48 1 27 1 pcp067_ev26_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev26_s0_20 <|
  checkEvenSegFast_nil (by decide)

theorem pcp067_ev26_s0 :
    OnRect 5170 5184 12405 12495 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp067_alpha 48 1 26
        27 1 48 1) :=
  pcp067_evenSeg 26 27 1 (by decide) 48 1 (by decide)
    pcp067_ev26_s0_boxes rfl pcp067_ev26_s0_ok

theorem pcp067_ev28_s0_0 :
    pcp067_evBoxOk 28
      ⟨29, 30, 1, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev28_s0_1 :
    pcp067_evBoxOk 28
      ⟨30, 31, 1, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev28_s0_2 :
    pcp067_evBoxOk 28
      ⟨31, 32, 1, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev28_s0_3 :
    pcp067_evBoxOk 28
      ⟨32, 33, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev28_s0_4 :
    pcp067_evBoxOk 28
      ⟨33, 34, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev28_s0_5 :
    pcp067_evBoxOk 28
      ⟨34, 35, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev28_s0_6 :
    pcp067_evBoxOk 28
      ⟨35, 36, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev28_s0_7 :
    pcp067_evBoxOk 28
      ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev28_s0_8 :
    pcp067_evBoxOk 28
      ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev28_s0_9 :
    pcp067_evBoxOk 28
      ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev28_s0_10 :
    pcp067_evBoxOk 28
      ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev28_s0_11 :
    pcp067_evBoxOk 28
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev28_s0_12 :
    pcp067_evBoxOk 28
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev28_s0_13 :
    pcp067_evBoxOk 28
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev28_s0_14 :
    pcp067_evBoxOk 28
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev28_s0_15 :
    pcp067_evBoxOk 28
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev28_s0_16 :
    pcp067_evBoxOk 28
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev28_s0_17 :
    pcp067_evBoxOk 28
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp067_ev28_s0_18 :
    pcp067_evBoxOk 28
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp067_ev28_s0_boxes : List EvenFastBox :=
  [⟨29, 30, 1, 10, 3, 1⟩, ⟨30, 31, 1, 9, 3, 1⟩, ⟨31, 32, 1, 9, 3, 1⟩, ⟨32, 33, 1, 8, 3, 1⟩,
   ⟨33, 34, 1, 8, 3, 1⟩, ⟨34, 35, 1, 7, 3, 1⟩, ⟨35, 36, 1, 7, 3, 1⟩, ⟨36, 37, 1, 6, 3, 1⟩,
   ⟨37, 38, 1, 6, 3, 1⟩, ⟨38, 39, 1, 5, 3, 1⟩, ⟨39, 40, 1, 5, 3, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩,
   ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩,
   ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp067_ev28_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp067_m11 pcp067_m12 pcp067_m22
      pcp067_m11Col pcp067_m12Col pcp067_m22Col
      pcp067_hsI pcp067_hσI pcp067_heI
      28 48 1 48 1 29 1 pcp067_ev28_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev28_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev28_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev28_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev28_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev28_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev28_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev28_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev28_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev28_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev28_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev28_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev28_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev28_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev28_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev28_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev28_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev28_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev28_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp067_ev28_s0_18 <|
  checkEvenSegFast_nil (by decide)

theorem pcp067_ev28_s0 :
    OnRect 5170 5184 12405 12495 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp067_alpha 48 1 28
        29 1 48 1) :=
  pcp067_evenSeg 28 29 1 (by decide) 48 1 (by decide)
    pcp067_ev28_s0_boxes rfl pcp067_ev28_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
