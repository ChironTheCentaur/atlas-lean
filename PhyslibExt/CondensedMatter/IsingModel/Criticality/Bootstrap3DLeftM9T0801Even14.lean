/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0801Core

/-!
# Mixed Even Chunk 14 for `[0.515,0.516]x[1.3985,1.399]` (`P46-C2b-7`)

Even spins `ℓ ∈ [36..42]` for `m9t08_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_01_ev36_0 :
    m9t08_01_evBoxOk 36 ⟨74, 75, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_1 :
    m9t08_01_evBoxOk 36 ⟨75, 76, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_2 :
    m9t08_01_evBoxOk 36 ⟨76, 77, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_3 :
    m9t08_01_evBoxOk 36 ⟨77, 78, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_4 :
    m9t08_01_evBoxOk 36 ⟨78, 79, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_5 :
    m9t08_01_evBoxOk 36 ⟨79, 80, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_6 :
    m9t08_01_evBoxOk 36 ⟨80, 81, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_7 :
    m9t08_01_evBoxOk 36 ⟨81, 82, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_8 :
    m9t08_01_evBoxOk 36 ⟨82, 83, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_9 :
    m9t08_01_evBoxOk 36 ⟨83, 84, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_10 :
    m9t08_01_evBoxOk 36 ⟨42, 43, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_11 :
    m9t08_01_evBoxOk 36 ⟨43, 44, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_12 :
    m9t08_01_evBoxOk 36 ⟨44, 45, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_13 :
    m9t08_01_evBoxOk 36 ⟨45, 46, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_14 :
    m9t08_01_evBoxOk 36 ⟨46, 47, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_15 :
    m9t08_01_evBoxOk 36 ⟨47, 48, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_16 :
    m9t08_01_evBoxOk 36 ⟨48, 49, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_17 :
    m9t08_01_evBoxOk 36 ⟨49, 50, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_18 :
    m9t08_01_evBoxOk 36 ⟨50, 51, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_19 :
    m9t08_01_evBoxOk 36 ⟨51, 52, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_20 :
    m9t08_01_evBoxOk 36 ⟨52, 53, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_21 :
    m9t08_01_evBoxOk 36 ⟨53, 54, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_22 :
    m9t08_01_evBoxOk 36 ⟨54, 55, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_23 :
    m9t08_01_evBoxOk 36 ⟨55, 56, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_24 :
    m9t08_01_evBoxOk 36 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_25 :
    m9t08_01_evBoxOk 36 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_26 :
    m9t08_01_evBoxOk 36 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev36_27 :
    m9t08_01_evBoxOk 36 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t08_01_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_01_m11 m9t08_01_m12 m9t08_01_m22
      m9t08_01_m11Col m9t08_01_m12Col m9t08_01_m22Col
      m9t08_01_hsI m9t08_01_hσI m9t08_01_heI
      36 60 1 37 1 m9t08_01_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev36_27 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t08_01_ev38_0 :
    m9t08_01_evBoxOk 38 ⟨78, 79, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_1 :
    m9t08_01_evBoxOk 38 ⟨79, 80, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_2 :
    m9t08_01_evBoxOk 38 ⟨80, 81, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_3 :
    m9t08_01_evBoxOk 38 ⟨81, 82, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_4 :
    m9t08_01_evBoxOk 38 ⟨82, 83, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_5 :
    m9t08_01_evBoxOk 38 ⟨83, 84, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_6 :
    m9t08_01_evBoxOk 38 ⟨84, 85, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_7 :
    m9t08_01_evBoxOk 38 ⟨85, 86, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_8 :
    m9t08_01_evBoxOk 38 ⟨86, 87, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_9 :
    m9t08_01_evBoxOk 38 ⟨87, 89, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_10 :
    m9t08_01_evBoxOk 38 ⟨89, 91, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_11 :
    m9t08_01_evBoxOk 38 ⟨91, 93, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_12 :
    m9t08_01_evBoxOk 38 ⟨93, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_13 :
    m9t08_01_evBoxOk 38 ⟨95, 97, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_14 :
    m9t08_01_evBoxOk 38 ⟨97, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_15 :
    m9t08_01_evBoxOk 38 ⟨99, 101, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_16 :
    m9t08_01_evBoxOk 38 ⟨101, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_17 :
    m9t08_01_evBoxOk 38 ⟨103, 105, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_18 :
    m9t08_01_evBoxOk 38 ⟨105, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_19 :
    m9t08_01_evBoxOk 38 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_20 :
    m9t08_01_evBoxOk 38 ⟨109, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_21 :
    m9t08_01_evBoxOk 38 ⟨111, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_22 :
    m9t08_01_evBoxOk 38 ⟨113, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_23 :
    m9t08_01_evBoxOk 38 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev38_24 :
    m9t08_01_evBoxOk 38 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t08_01_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_01_m11 m9t08_01_m12 m9t08_01_m22
      m9t08_01_m11Col m9t08_01_m12Col m9t08_01_m22Col
      m9t08_01_hsI m9t08_01_hσI m9t08_01_heI
      38 60 1 39 1 m9t08_01_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev38_24 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t08_01_ev40_0 :
    m9t08_01_evBoxOk 40 ⟨82, 83, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_1 :
    m9t08_01_evBoxOk 40 ⟨83, 84, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_2 :
    m9t08_01_evBoxOk 40 ⟨84, 85, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_3 :
    m9t08_01_evBoxOk 40 ⟨85, 86, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_4 :
    m9t08_01_evBoxOk 40 ⟨86, 87, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_5 :
    m9t08_01_evBoxOk 40 ⟨87, 88, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_6 :
    m9t08_01_evBoxOk 40 ⟨88, 89, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_7 :
    m9t08_01_evBoxOk 40 ⟨89, 90, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_8 :
    m9t08_01_evBoxOk 40 ⟨90, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_9 :
    m9t08_01_evBoxOk 40 ⟨91, 93, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_10 :
    m9t08_01_evBoxOk 40 ⟨93, 95, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_11 :
    m9t08_01_evBoxOk 40 ⟨95, 97, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_12 :
    m9t08_01_evBoxOk 40 ⟨97, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_13 :
    m9t08_01_evBoxOk 40 ⟨99, 101, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_14 :
    m9t08_01_evBoxOk 40 ⟨101, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_15 :
    m9t08_01_evBoxOk 40 ⟨103, 105, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_16 :
    m9t08_01_evBoxOk 40 ⟨105, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_17 :
    m9t08_01_evBoxOk 40 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_18 :
    m9t08_01_evBoxOk 40 ⟨109, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_19 :
    m9t08_01_evBoxOk 40 ⟨111, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_20 :
    m9t08_01_evBoxOk 40 ⟨113, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_21 :
    m9t08_01_evBoxOk 40 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev40_22 :
    m9t08_01_evBoxOk 40 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t08_01_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_01_m11 m9t08_01_m12 m9t08_01_m22
      m9t08_01_m11Col m9t08_01_m12Col m9t08_01_m22Col
      m9t08_01_hsI m9t08_01_hσI m9t08_01_heI
      40 60 1 41 1 m9t08_01_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev40_22 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t08_01_ev42_0 :
    m9t08_01_evBoxOk 42 ⟨86, 87, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_1 :
    m9t08_01_evBoxOk 42 ⟨87, 88, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_2 :
    m9t08_01_evBoxOk 42 ⟨88, 89, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_3 :
    m9t08_01_evBoxOk 42 ⟨89, 90, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_4 :
    m9t08_01_evBoxOk 42 ⟨90, 91, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_5 :
    m9t08_01_evBoxOk 42 ⟨91, 92, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_6 :
    m9t08_01_evBoxOk 42 ⟨92, 93, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_7 :
    m9t08_01_evBoxOk 42 ⟨93, 94, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_8 :
    m9t08_01_evBoxOk 42 ⟨47, 48, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_9 :
    m9t08_01_evBoxOk 42 ⟨48, 49, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_10 :
    m9t08_01_evBoxOk 42 ⟨49, 50, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_11 :
    m9t08_01_evBoxOk 42 ⟨50, 51, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_12 :
    m9t08_01_evBoxOk 42 ⟨51, 52, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_13 :
    m9t08_01_evBoxOk 42 ⟨52, 53, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_14 :
    m9t08_01_evBoxOk 42 ⟨53, 54, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_15 :
    m9t08_01_evBoxOk 42 ⟨54, 55, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_16 :
    m9t08_01_evBoxOk 42 ⟨55, 56, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_17 :
    m9t08_01_evBoxOk 42 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_18 :
    m9t08_01_evBoxOk 42 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_19 :
    m9t08_01_evBoxOk 42 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t08_01_ev42_20 :
    m9t08_01_evBoxOk 42 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t08_01_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_01_m11 m9t08_01_m12 m9t08_01_m22
      m9t08_01_m11Col m9t08_01_m12Col m9t08_01_m22Col
      m9t08_01_hsI m9t08_01_hσI m9t08_01_heI
      42 60 1 43 1 m9t08_01_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_01_ev42_20 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
