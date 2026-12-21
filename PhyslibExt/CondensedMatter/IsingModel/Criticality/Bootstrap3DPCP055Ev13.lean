/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP055Core

/-!
# Parent Even Continuum Chunk 13 for `[129/250,517/1000]x[961/800,969/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp055_ev32_s0_0 :
    pcp055_evBoxOk 32
      ⟨33, 34, 1, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev32_s0_1 :
    pcp055_evBoxOk 32
      ⟨34, 35, 1, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev32_s0_2 :
    pcp055_evBoxOk 32
      ⟨35, 36, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev32_s0_3 :
    pcp055_evBoxOk 32
      ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev32_s0_4 :
    pcp055_evBoxOk 32
      ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev32_s0_5 :
    pcp055_evBoxOk 32
      ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev32_s0_6 :
    pcp055_evBoxOk 32
      ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev32_s0_7 :
    pcp055_evBoxOk 32
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev32_s0_8 :
    pcp055_evBoxOk 32
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev32_s0_9 :
    pcp055_evBoxOk 32
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev32_s0_10 :
    pcp055_evBoxOk 32
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev32_s0_11 :
    pcp055_evBoxOk 32
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev32_s0_12 :
    pcp055_evBoxOk 32
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev32_s0_13 :
    pcp055_evBoxOk 32
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev32_s0_14 :
    pcp055_evBoxOk 32
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp055_ev32_s0_boxes : List EvenFastBox :=
  [⟨33, 34, 1, 8, 4, 1⟩, ⟨34, 35, 1, 7, 4, 1⟩, ⟨35, 36, 1, 7, 3, 1⟩, ⟨36, 37, 1, 6, 3, 1⟩,
   ⟨37, 38, 1, 6, 3, 1⟩, ⟨38, 39, 1, 5, 3, 1⟩, ⟨39, 40, 1, 5, 3, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩,
   ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩,
   ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp055_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp055_m11 pcp055_m12 pcp055_m22
      pcp055_m11Col pcp055_m12Col pcp055_m22Col
      pcp055_hsI pcp055_hσI pcp055_heI
      32 48 1 48 1 33 1 pcp055_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev32_s0_14 <|
  checkEvenSegFast_nil (by decide)

theorem pcp055_ev32_s0 :
    OnRect 2064 2068 4805 4845 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 32
        33 1 48 1) :=
  pcp055_evenSeg 32 33 1 (by decide) 48 1 (by decide)
    pcp055_ev32_s0_boxes rfl pcp055_ev32_s0_ok

theorem pcp055_ev34_s0_0 :
    pcp055_evBoxOk 34
      ⟨35, 36, 1, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev34_s0_1 :
    pcp055_evBoxOk 34
      ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev34_s0_2 :
    pcp055_evBoxOk 34
      ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev34_s0_3 :
    pcp055_evBoxOk 34
      ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev34_s0_4 :
    pcp055_evBoxOk 34
      ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev34_s0_5 :
    pcp055_evBoxOk 34
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev34_s0_6 :
    pcp055_evBoxOk 34
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev34_s0_7 :
    pcp055_evBoxOk 34
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev34_s0_8 :
    pcp055_evBoxOk 34
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev34_s0_9 :
    pcp055_evBoxOk 34
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev34_s0_10 :
    pcp055_evBoxOk 34
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev34_s0_11 :
    pcp055_evBoxOk 34
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev34_s0_12 :
    pcp055_evBoxOk 34
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp055_ev34_s0_boxes : List EvenFastBox :=
  [⟨35, 36, 1, 7, 4, 1⟩, ⟨36, 37, 1, 6, 3, 1⟩, ⟨37, 38, 1, 6, 3, 1⟩, ⟨38, 39, 1, 5, 3, 1⟩,
   ⟨39, 40, 1, 5, 3, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩, ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩,
   ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩,
   ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp055_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp055_m11 pcp055_m12 pcp055_m22
      pcp055_m11Col pcp055_m12Col pcp055_m22Col
      pcp055_hsI pcp055_hσI pcp055_heI
      34 48 1 48 1 35 1 pcp055_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev34_s0_12 <|
  checkEvenSegFast_nil (by decide)

theorem pcp055_ev34_s0 :
    OnRect 2064 2068 4805 4845 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 34
        35 1 48 1) :=
  pcp055_evenSeg 34 35 1 (by decide) 48 1 (by decide)
    pcp055_ev34_s0_boxes rfl pcp055_ev34_s0_ok

theorem pcp055_ev36_s0_0 :
    pcp055_evBoxOk 36
      ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev36_s0_1 :
    pcp055_evBoxOk 36
      ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev36_s0_2 :
    pcp055_evBoxOk 36
      ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev36_s0_3 :
    pcp055_evBoxOk 36
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev36_s0_4 :
    pcp055_evBoxOk 36
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev36_s0_5 :
    pcp055_evBoxOk 36
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev36_s0_6 :
    pcp055_evBoxOk 36
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev36_s0_7 :
    pcp055_evBoxOk 36
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev36_s0_8 :
    pcp055_evBoxOk 36
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev36_s0_9 :
    pcp055_evBoxOk 36
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev36_s0_10 :
    pcp055_evBoxOk 36
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp055_ev36_s0_boxes : List EvenFastBox :=
  [⟨37, 38, 1, 6, 4, 1⟩, ⟨38, 39, 1, 5, 3, 1⟩, ⟨39, 40, 1, 5, 3, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩,
   ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩,
   ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp055_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp055_m11 pcp055_m12 pcp055_m22
      pcp055_m11Col pcp055_m12Col pcp055_m22Col
      pcp055_hsI pcp055_hσI pcp055_heI
      36 48 1 48 1 37 1 pcp055_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev36_s0_10 <|
  checkEvenSegFast_nil (by decide)

theorem pcp055_ev36_s0 :
    OnRect 2064 2068 4805 4845 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 36
        37 1 48 1) :=
  pcp055_evenSeg 36 37 1 (by decide) 48 1 (by decide)
    pcp055_ev36_s0_boxes rfl pcp055_ev36_s0_ok

theorem pcp055_ev38_s0_0 :
    pcp055_evBoxOk 38
      ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev38_s0_1 :
    pcp055_evBoxOk 38
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev38_s0_2 :
    pcp055_evBoxOk 38
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev38_s0_3 :
    pcp055_evBoxOk 38
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev38_s0_4 :
    pcp055_evBoxOk 38
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev38_s0_5 :
    pcp055_evBoxOk 38
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev38_s0_6 :
    pcp055_evBoxOk 38
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev38_s0_7 :
    pcp055_evBoxOk 38
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev38_s0_8 :
    pcp055_evBoxOk 38
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp055_ev38_s0_boxes : List EvenFastBox :=
  [⟨39, 40, 1, 5, 4, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩, ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩,
   ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩,
   ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp055_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp055_m11 pcp055_m12 pcp055_m22
      pcp055_m11Col pcp055_m12Col pcp055_m22Col
      pcp055_hsI pcp055_hσI pcp055_heI
      38 48 1 48 1 39 1 pcp055_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev38_s0_8 <|
  checkEvenSegFast_nil (by decide)

theorem pcp055_ev38_s0 :
    OnRect 2064 2068 4805 4845 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 38
        39 1 48 1) :=
  pcp055_evenSeg 38 39 1 (by decide) 48 1 (by decide)
    pcp055_ev38_s0_boxes rfl pcp055_ev38_s0_ok

theorem pcp055_ev40_s0_0 :
    pcp055_evBoxOk 40
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev40_s0_1 :
    pcp055_evBoxOk 40
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev40_s0_2 :
    pcp055_evBoxOk 40
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev40_s0_3 :
    pcp055_evBoxOk 40
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev40_s0_4 :
    pcp055_evBoxOk 40
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev40_s0_5 :
    pcp055_evBoxOk 40
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev40_s0_6 :
    pcp055_evBoxOk 40
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp055_ev40_s0_boxes : List EvenFastBox :=
  [⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩,
   ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp055_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp055_m11 pcp055_m12 pcp055_m22
      pcp055_m11Col pcp055_m12Col pcp055_m22Col
      pcp055_hsI pcp055_hσI pcp055_heI
      40 48 1 48 1 41 1 pcp055_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev40_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp055_ev40_s0 :
    OnRect 2064 2068 4805 4845 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 40
        41 1 48 1) :=
  pcp055_evenSeg 40 41 1 (by decide) 48 1 (by decide)
    pcp055_ev40_s0_boxes rfl pcp055_ev40_s0_ok

theorem pcp055_ev42_s0_0 :
    pcp055_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev42_s0_1 :
    pcp055_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev42_s0_2 :
    pcp055_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev42_s0_3 :
    pcp055_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev42_s0_4 :
    pcp055_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp055_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩,
   ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp055_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp055_m11 pcp055_m12 pcp055_m22
      pcp055_m11Col pcp055_m12Col pcp055_m22Col
      pcp055_hsI pcp055_hσI pcp055_heI
      42 48 1 48 1 43 1 pcp055_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp055_ev42_s0 :
    OnRect 2064 2068 4805 4845 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 42
        43 1 48 1) :=
  pcp055_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp055_ev42_s0_boxes rfl pcp055_ev42_s0_ok

theorem pcp055_ev44_s0_0 :
    pcp055_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev44_s0_1 :
    pcp055_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp055_ev44_s0_2 :
    pcp055_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp055_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp055_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp055_m11 pcp055_m12 pcp055_m22
      pcp055_m11Col pcp055_m12Col pcp055_m22Col
      pcp055_hsI pcp055_hσI pcp055_heI
      44 48 1 48 1 45 1 pcp055_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp055_ev44_s0 :
    OnRect 2064 2068 4805 4845 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 44
        45 1 48 1) :=
  pcp055_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp055_ev44_s0_boxes rfl pcp055_ev44_s0_ok

theorem pcp055_ev46_s0_0 :
    pcp055_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp055_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp055_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp055_m11 pcp055_m12 pcp055_m22
      pcp055_m11Col pcp055_m12Col pcp055_m22Col
      pcp055_hsI pcp055_hσI pcp055_heI
      46 48 1 48 1 47 1 pcp055_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp055_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp055_ev46_s0 :
    OnRect 2064 2068 4805 4845 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 46
        47 1 48 1) :=
  pcp055_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp055_ev46_s0_boxes rfl pcp055_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
