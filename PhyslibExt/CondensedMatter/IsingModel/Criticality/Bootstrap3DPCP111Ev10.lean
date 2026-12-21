/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP111Core

/-!
# Parent Even Continuum Chunk 10 for `[517/1000,324/625]x[5277/4000,2113/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp111_ev26_s0_0 :
    pcp111_evBoxOk 26
      ⟨27, 28, 1, 11, 6, 1⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_1 :
    pcp111_evBoxOk 26
      ⟨28, 29, 1, 10, 4, 1⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_2 :
    pcp111_evBoxOk 26
      ⟨29, 30, 1, 10, 4, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_3 :
    pcp111_evBoxOk 26
      ⟨30, 31, 1, 9, 4, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_4 :
    pcp111_evBoxOk 26
      ⟨31, 32, 1, 9, 4, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_5 :
    pcp111_evBoxOk 26
      ⟨32, 33, 1, 8, 4, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_6 :
    pcp111_evBoxOk 26
      ⟨33, 34, 1, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_7 :
    pcp111_evBoxOk 26
      ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_8 :
    pcp111_evBoxOk 26
      ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_9 :
    pcp111_evBoxOk 26
      ⟨36, 37, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_10 :
    pcp111_evBoxOk 26
      ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_11 :
    pcp111_evBoxOk 26
      ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_12 :
    pcp111_evBoxOk 26
      ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_13 :
    pcp111_evBoxOk 26
      ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_14 :
    pcp111_evBoxOk 26
      ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_15 :
    pcp111_evBoxOk 26
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_16 :
    pcp111_evBoxOk 26
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_17 :
    pcp111_evBoxOk 26
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_18 :
    pcp111_evBoxOk 26
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_19 :
    pcp111_evBoxOk 26
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev26_s0_20 :
    pcp111_evBoxOk 26
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp111_ev26_s0_boxes : List EvenFastBox :=
  [⟨27, 28, 1, 11, 6, 1⟩, ⟨28, 29, 1, 10, 4, 1⟩, ⟨29, 30, 1, 10, 4, 0⟩, ⟨30, 31, 1, 9, 4, 0⟩,
   ⟨31, 32, 1, 9, 4, 0⟩, ⟨32, 33, 1, 8, 4, 0⟩, ⟨33, 34, 1, 8, 3, 0⟩, ⟨34, 35, 1, 7, 3, 0⟩,
   ⟨35, 36, 1, 7, 3, 0⟩, ⟨36, 37, 1, 6, 4, 0⟩, ⟨37, 38, 1, 6, 4, 0⟩, ⟨38, 39, 1, 5, 4, 0⟩,
   ⟨39, 40, 1, 5, 4, 0⟩, ⟨40, 41, 1, 4, 4, 0⟩, ⟨41, 42, 1, 4, 4, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp111_ev26_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp111_m11 pcp111_m12 pcp111_m22
      pcp111_m11Col pcp111_m12Col pcp111_m22Col
      pcp111_hsI pcp111_hσI pcp111_heI
      26 48 1 48 1 27 1 pcp111_ev26_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev26_s0_20 <|
  checkEvenSegFast_nil (by decide)

theorem pcp111_ev26_s0 :
    OnRect 20680 20736 52770 52825 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 26
        27 1 48 1) :=
  pcp111_evenSeg 26 27 1 (by decide) 48 1 (by decide)
    pcp111_ev26_s0_boxes rfl pcp111_ev26_s0_ok

theorem pcp111_ev28_s0_0 :
    pcp111_evBoxOk 28
      ⟨29, 30, 1, 10, 4, 1⟩ = true := by
  decide +kernel
theorem pcp111_ev28_s0_1 :
    pcp111_evBoxOk 28
      ⟨30, 31, 1, 9, 4, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev28_s0_2 :
    pcp111_evBoxOk 28
      ⟨31, 32, 1, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev28_s0_3 :
    pcp111_evBoxOk 28
      ⟨32, 33, 1, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev28_s0_4 :
    pcp111_evBoxOk 28
      ⟨33, 34, 1, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev28_s0_5 :
    pcp111_evBoxOk 28
      ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev28_s0_6 :
    pcp111_evBoxOk 28
      ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev28_s0_7 :
    pcp111_evBoxOk 28
      ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev28_s0_8 :
    pcp111_evBoxOk 28
      ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev28_s0_9 :
    pcp111_evBoxOk 28
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev28_s0_10 :
    pcp111_evBoxOk 28
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev28_s0_11 :
    pcp111_evBoxOk 28
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev28_s0_12 :
    pcp111_evBoxOk 28
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev28_s0_13 :
    pcp111_evBoxOk 28
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev28_s0_14 :
    pcp111_evBoxOk 28
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev28_s0_15 :
    pcp111_evBoxOk 28
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev28_s0_16 :
    pcp111_evBoxOk 28
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev28_s0_17 :
    pcp111_evBoxOk 28
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev28_s0_18 :
    pcp111_evBoxOk 28
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp111_ev28_s0_boxes : List EvenFastBox :=
  [⟨29, 30, 1, 10, 4, 1⟩, ⟨30, 31, 1, 9, 4, 0⟩, ⟨31, 32, 1, 9, 3, 0⟩, ⟨32, 33, 1, 8, 3, 0⟩,
   ⟨33, 34, 1, 8, 3, 0⟩, ⟨34, 35, 1, 7, 3, 0⟩, ⟨35, 36, 1, 7, 3, 0⟩, ⟨36, 37, 1, 6, 3, 0⟩,
   ⟨37, 38, 1, 6, 3, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩, ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩,
   ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp111_ev28_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp111_m11 pcp111_m12 pcp111_m22
      pcp111_m11Col pcp111_m12Col pcp111_m22Col
      pcp111_hsI pcp111_hσI pcp111_heI
      28 48 1 48 1 29 1 pcp111_ev28_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev28_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev28_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev28_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev28_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev28_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev28_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev28_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev28_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev28_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev28_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev28_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev28_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev28_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev28_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev28_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev28_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev28_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev28_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev28_s0_18 <|
  checkEvenSegFast_nil (by decide)

theorem pcp111_ev28_s0 :
    OnRect 20680 20736 52770 52825 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 28
        29 1 48 1) :=
  pcp111_evenSeg 28 29 1 (by decide) 48 1 (by decide)
    pcp111_ev28_s0_boxes rfl pcp111_ev28_s0_ok

theorem pcp111_ev30_s0_0 :
    pcp111_evBoxOk 30
      ⟨31, 32, 1, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp111_ev30_s0_1 :
    pcp111_evBoxOk 30
      ⟨32, 33, 1, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev30_s0_2 :
    pcp111_evBoxOk 30
      ⟨33, 34, 1, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev30_s0_3 :
    pcp111_evBoxOk 30
      ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev30_s0_4 :
    pcp111_evBoxOk 30
      ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev30_s0_5 :
    pcp111_evBoxOk 30
      ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev30_s0_6 :
    pcp111_evBoxOk 30
      ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev30_s0_7 :
    pcp111_evBoxOk 30
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev30_s0_8 :
    pcp111_evBoxOk 30
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev30_s0_9 :
    pcp111_evBoxOk 30
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev30_s0_10 :
    pcp111_evBoxOk 30
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev30_s0_11 :
    pcp111_evBoxOk 30
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev30_s0_12 :
    pcp111_evBoxOk 30
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev30_s0_13 :
    pcp111_evBoxOk 30
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev30_s0_14 :
    pcp111_evBoxOk 30
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev30_s0_15 :
    pcp111_evBoxOk 30
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev30_s0_16 :
    pcp111_evBoxOk 30
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp111_ev30_s0_boxes : List EvenFastBox :=
  [⟨31, 32, 1, 9, 4, 1⟩, ⟨32, 33, 1, 8, 3, 0⟩, ⟨33, 34, 1, 8, 3, 0⟩, ⟨34, 35, 1, 7, 3, 0⟩,
   ⟨35, 36, 1, 7, 3, 0⟩, ⟨36, 37, 1, 6, 3, 0⟩, ⟨37, 38, 1, 6, 3, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩,
   ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp111_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp111_m11 pcp111_m12 pcp111_m22
      pcp111_m11Col pcp111_m12Col pcp111_m22Col
      pcp111_hsI pcp111_hσI pcp111_heI
      30 48 1 48 1 31 1 pcp111_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev30_s0_16 <|
  checkEvenSegFast_nil (by decide)

theorem pcp111_ev30_s0 :
    OnRect 20680 20736 52770 52825 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 30
        31 1 48 1) :=
  pcp111_evenSeg 30 31 1 (by decide) 48 1 (by decide)
    pcp111_ev30_s0_boxes rfl pcp111_ev30_s0_ok

theorem pcp111_ev32_s0_0 :
    pcp111_evBoxOk 32
      ⟨33, 34, 1, 8, 4, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev32_s0_1 :
    pcp111_evBoxOk 32
      ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev32_s0_2 :
    pcp111_evBoxOk 32
      ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev32_s0_3 :
    pcp111_evBoxOk 32
      ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev32_s0_4 :
    pcp111_evBoxOk 32
      ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev32_s0_5 :
    pcp111_evBoxOk 32
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev32_s0_6 :
    pcp111_evBoxOk 32
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev32_s0_7 :
    pcp111_evBoxOk 32
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev32_s0_8 :
    pcp111_evBoxOk 32
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev32_s0_9 :
    pcp111_evBoxOk 32
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev32_s0_10 :
    pcp111_evBoxOk 32
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev32_s0_11 :
    pcp111_evBoxOk 32
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev32_s0_12 :
    pcp111_evBoxOk 32
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev32_s0_13 :
    pcp111_evBoxOk 32
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev32_s0_14 :
    pcp111_evBoxOk 32
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp111_ev32_s0_boxes : List EvenFastBox :=
  [⟨33, 34, 1, 8, 4, 0⟩, ⟨34, 35, 1, 7, 3, 0⟩, ⟨35, 36, 1, 7, 3, 0⟩, ⟨36, 37, 1, 6, 3, 0⟩,
   ⟨37, 38, 1, 6, 3, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩, ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩,
   ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp111_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp111_m11 pcp111_m12 pcp111_m22
      pcp111_m11Col pcp111_m12Col pcp111_m22Col
      pcp111_hsI pcp111_hσI pcp111_heI
      32 48 1 48 1 33 1 pcp111_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev32_s0_14 <|
  checkEvenSegFast_nil (by decide)

theorem pcp111_ev32_s0 :
    OnRect 20680 20736 52770 52825 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 32
        33 1 48 1) :=
  pcp111_evenSeg 32 33 1 (by decide) 48 1 (by decide)
    pcp111_ev32_s0_boxes rfl pcp111_ev32_s0_ok

theorem pcp111_ev34_s0_0 :
    pcp111_evBoxOk 34
      ⟨35, 36, 1, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev34_s0_1 :
    pcp111_evBoxOk 34
      ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev34_s0_2 :
    pcp111_evBoxOk 34
      ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev34_s0_3 :
    pcp111_evBoxOk 34
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev34_s0_4 :
    pcp111_evBoxOk 34
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev34_s0_5 :
    pcp111_evBoxOk 34
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev34_s0_6 :
    pcp111_evBoxOk 34
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev34_s0_7 :
    pcp111_evBoxOk 34
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev34_s0_8 :
    pcp111_evBoxOk 34
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev34_s0_9 :
    pcp111_evBoxOk 34
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev34_s0_10 :
    pcp111_evBoxOk 34
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev34_s0_11 :
    pcp111_evBoxOk 34
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev34_s0_12 :
    pcp111_evBoxOk 34
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp111_ev34_s0_boxes : List EvenFastBox :=
  [⟨35, 36, 1, 7, 4, 0⟩, ⟨36, 37, 1, 6, 3, 0⟩, ⟨37, 38, 1, 6, 3, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩,
   ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp111_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp111_m11 pcp111_m12 pcp111_m22
      pcp111_m11Col pcp111_m12Col pcp111_m22Col
      pcp111_hsI pcp111_hσI pcp111_heI
      34 48 1 48 1 35 1 pcp111_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev34_s0_12 <|
  checkEvenSegFast_nil (by decide)

theorem pcp111_ev34_s0 :
    OnRect 20680 20736 52770 52825 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 34
        35 1 48 1) :=
  pcp111_evenSeg 34 35 1 (by decide) 48 1 (by decide)
    pcp111_ev34_s0_boxes rfl pcp111_ev34_s0_ok

theorem pcp111_ev36_s0_0 :
    pcp111_evBoxOk 36
      ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev36_s0_1 :
    pcp111_evBoxOk 36
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev36_s0_2 :
    pcp111_evBoxOk 36
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev36_s0_3 :
    pcp111_evBoxOk 36
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev36_s0_4 :
    pcp111_evBoxOk 36
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev36_s0_5 :
    pcp111_evBoxOk 36
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev36_s0_6 :
    pcp111_evBoxOk 36
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev36_s0_7 :
    pcp111_evBoxOk 36
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev36_s0_8 :
    pcp111_evBoxOk 36
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev36_s0_9 :
    pcp111_evBoxOk 36
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev36_s0_10 :
    pcp111_evBoxOk 36
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp111_ev36_s0_boxes : List EvenFastBox :=
  [⟨37, 38, 1, 6, 4, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩, ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩,
   ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp111_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp111_m11 pcp111_m12 pcp111_m22
      pcp111_m11Col pcp111_m12Col pcp111_m22Col
      pcp111_hsI pcp111_hσI pcp111_heI
      36 48 1 48 1 37 1 pcp111_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev36_s0_10 <|
  checkEvenSegFast_nil (by decide)

theorem pcp111_ev36_s0 :
    OnRect 20680 20736 52770 52825 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 36
        37 1 48 1) :=
  pcp111_evenSeg 36 37 1 (by decide) 48 1 (by decide)
    pcp111_ev36_s0_boxes rfl pcp111_ev36_s0_ok

theorem pcp111_ev38_s0_0 :
    pcp111_evBoxOk 38
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev38_s0_1 :
    pcp111_evBoxOk 38
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev38_s0_2 :
    pcp111_evBoxOk 38
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev38_s0_3 :
    pcp111_evBoxOk 38
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev38_s0_4 :
    pcp111_evBoxOk 38
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev38_s0_5 :
    pcp111_evBoxOk 38
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev38_s0_6 :
    pcp111_evBoxOk 38
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev38_s0_7 :
    pcp111_evBoxOk 38
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev38_s0_8 :
    pcp111_evBoxOk 38
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp111_ev38_s0_boxes : List EvenFastBox :=
  [⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp111_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp111_m11 pcp111_m12 pcp111_m22
      pcp111_m11Col pcp111_m12Col pcp111_m22Col
      pcp111_hsI pcp111_hσI pcp111_heI
      38 48 1 48 1 39 1 pcp111_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev38_s0_8 <|
  checkEvenSegFast_nil (by decide)

theorem pcp111_ev38_s0 :
    OnRect 20680 20736 52770 52825 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 38
        39 1 48 1) :=
  pcp111_evenSeg 38 39 1 (by decide) 48 1 (by decide)
    pcp111_ev38_s0_boxes rfl pcp111_ev38_s0_ok

theorem pcp111_ev40_s0_0 :
    pcp111_evBoxOk 40
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev40_s0_1 :
    pcp111_evBoxOk 40
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev40_s0_2 :
    pcp111_evBoxOk 40
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev40_s0_3 :
    pcp111_evBoxOk 40
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev40_s0_4 :
    pcp111_evBoxOk 40
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev40_s0_5 :
    pcp111_evBoxOk 40
      ⟨46, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp111_ev40_s0_boxes : List EvenFastBox :=
  [⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 48, 1, 1, 1, 1⟩]
theorem pcp111_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp111_m11 pcp111_m12 pcp111_m22
      pcp111_m11Col pcp111_m12Col pcp111_m22Col
      pcp111_hsI pcp111_hσI pcp111_heI
      40 48 1 48 1 41 1 pcp111_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev40_s0_5 <|
  checkEvenSegFast_nil (by decide)

theorem pcp111_ev40_s0 :
    OnRect 20680 20736 52770 52825 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 40
        41 1 48 1) :=
  pcp111_evenSeg 40 41 1 (by decide) 48 1 (by decide)
    pcp111_ev40_s0_boxes rfl pcp111_ev40_s0_ok

theorem pcp111_ev42_s0_0 :
    pcp111_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev42_s0_1 :
    pcp111_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev42_s0_2 :
    pcp111_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev42_s0_3 :
    pcp111_evBoxOk 42
      ⟨46, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp111_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 48, 1, 1, 1, 1⟩]
theorem pcp111_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp111_m11 pcp111_m12 pcp111_m22
      pcp111_m11Col pcp111_m12Col pcp111_m22Col
      pcp111_hsI pcp111_hσI pcp111_heI
      42 48 1 48 1 43 1 pcp111_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev42_s0_3 <|
  checkEvenSegFast_nil (by decide)

theorem pcp111_ev42_s0 :
    OnRect 20680 20736 52770 52825 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 42
        43 1 48 1) :=
  pcp111_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp111_ev42_s0_boxes rfl pcp111_ev42_s0_ok

theorem pcp111_ev44_s0_0 :
    pcp111_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev44_s0_1 :
    pcp111_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp111_ev44_s0_2 :
    pcp111_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp111_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp111_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp111_m11 pcp111_m12 pcp111_m22
      pcp111_m11Col pcp111_m12Col pcp111_m22Col
      pcp111_hsI pcp111_hσI pcp111_heI
      44 48 1 48 1 45 1 pcp111_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp111_ev44_s0 :
    OnRect 20680 20736 52770 52825 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 44
        45 1 48 1) :=
  pcp111_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp111_ev44_s0_boxes rfl pcp111_ev44_s0_ok

theorem pcp111_ev46_s0_0 :
    pcp111_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp111_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp111_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp111_m11 pcp111_m12 pcp111_m22
      pcp111_m11Col pcp111_m12Col pcp111_m22Col
      pcp111_hsI pcp111_hσI pcp111_heI
      46 48 1 48 1 47 1 pcp111_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp111_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp111_ev46_s0 :
    OnRect 20680 20736 52770 52825 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 46
        47 1 48 1) :=
  pcp111_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp111_ev46_s0_boxes rfl pcp111_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
