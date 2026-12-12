/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0603Core

/-!
# Mixed Even Chunk 13 for `[0.515,0.516]x[1.3955,1.396]` (`P46-C2b-7`)

Even spins `ℓ ∈ [30..34]` for `m9t06_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06_03_ev30_0 :
    m9t06_03_evBoxOk 30 ⟨124, 125, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_1 :
    m9t06_03_evBoxOk 30 ⟨125, 126, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_2 :
    m9t06_03_evBoxOk 30 ⟨126, 127, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_3 :
    m9t06_03_evBoxOk 30 ⟨127, 128, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_4 :
    m9t06_03_evBoxOk 30 ⟨128, 129, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_5 :
    m9t06_03_evBoxOk 30 ⟨129, 130, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_6 :
    m9t06_03_evBoxOk 30 ⟨130, 131, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_7 :
    m9t06_03_evBoxOk 30 ⟨131, 132, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_8 :
    m9t06_03_evBoxOk 30 ⟨66, 67, 2, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_9 :
    m9t06_03_evBoxOk 30 ⟨67, 68, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_10 :
    m9t06_03_evBoxOk 30 ⟨68, 69, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_11 :
    m9t06_03_evBoxOk 30 ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_12 :
    m9t06_03_evBoxOk 30 ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_13 :
    m9t06_03_evBoxOk 30 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_14 :
    m9t06_03_evBoxOk 30 ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_15 :
    m9t06_03_evBoxOk 30 ⟨73, 74, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_16 :
    m9t06_03_evBoxOk 30 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_17 :
    m9t06_03_evBoxOk 30 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_18 :
    m9t06_03_evBoxOk 30 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_19 :
    m9t06_03_evBoxOk 30 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_20 :
    m9t06_03_evBoxOk 30 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_21 :
    m9t06_03_evBoxOk 30 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_22 :
    m9t06_03_evBoxOk 30 ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_23 :
    m9t06_03_evBoxOk 30 ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_24 :
    m9t06_03_evBoxOk 30 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_25 :
    m9t06_03_evBoxOk 30 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_26 :
    m9t06_03_evBoxOk 30 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_27 :
    m9t06_03_evBoxOk 30 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_28 :
    m9t06_03_evBoxOk 30 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev30_29 :
    m9t06_03_evBoxOk 30 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t06_03_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      30 48 1 31 1 m9t06_03_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev30_29 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t06_03_ev32_0 :
    m9t06_03_evBoxOk 32 ⟨66, 67, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_1 :
    m9t06_03_evBoxOk 32 ⟨67, 68, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_2 :
    m9t06_03_evBoxOk 32 ⟨68, 69, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_3 :
    m9t06_03_evBoxOk 32 ⟨69, 70, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_4 :
    m9t06_03_evBoxOk 32 ⟨70, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_5 :
    m9t06_03_evBoxOk 32 ⟨71, 72, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_6 :
    m9t06_03_evBoxOk 32 ⟨72, 73, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_7 :
    m9t06_03_evBoxOk 32 ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_8 :
    m9t06_03_evBoxOk 32 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_9 :
    m9t06_03_evBoxOk 32 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_10 :
    m9t06_03_evBoxOk 32 ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_11 :
    m9t06_03_evBoxOk 32 ⟨77, 78, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_12 :
    m9t06_03_evBoxOk 32 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_13 :
    m9t06_03_evBoxOk 32 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_14 :
    m9t06_03_evBoxOk 32 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_15 :
    m9t06_03_evBoxOk 32 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_16 :
    m9t06_03_evBoxOk 32 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_17 :
    m9t06_03_evBoxOk 32 ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_18 :
    m9t06_03_evBoxOk 32 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_19 :
    m9t06_03_evBoxOk 32 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_20 :
    m9t06_03_evBoxOk 32 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_21 :
    m9t06_03_evBoxOk 32 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_22 :
    m9t06_03_evBoxOk 32 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev32_23 :
    m9t06_03_evBoxOk 32 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t06_03_ev32_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      32 48 1 33 1 m9t06_03_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev32_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t06_03_ev34_0 :
    m9t06_03_evBoxOk 34 ⟨70, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_1 :
    m9t06_03_evBoxOk 34 ⟨71, 72, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_2 :
    m9t06_03_evBoxOk 34 ⟨72, 73, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_3 :
    m9t06_03_evBoxOk 34 ⟨73, 74, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_4 :
    m9t06_03_evBoxOk 34 ⟨74, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_5 :
    m9t06_03_evBoxOk 34 ⟨75, 76, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_6 :
    m9t06_03_evBoxOk 34 ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_7 :
    m9t06_03_evBoxOk 34 ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_8 :
    m9t06_03_evBoxOk 34 ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_9 :
    m9t06_03_evBoxOk 34 ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_10 :
    m9t06_03_evBoxOk 34 ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_11 :
    m9t06_03_evBoxOk 34 ⟨81, 82, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_12 :
    m9t06_03_evBoxOk 34 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_13 :
    m9t06_03_evBoxOk 34 ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_14 :
    m9t06_03_evBoxOk 34 ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_15 :
    m9t06_03_evBoxOk 34 ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_16 :
    m9t06_03_evBoxOk 34 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_17 :
    m9t06_03_evBoxOk 34 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_18 :
    m9t06_03_evBoxOk 34 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_19 :
    m9t06_03_evBoxOk 34 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev34_20 :
    m9t06_03_evBoxOk 34 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t06_03_ev34_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      34 48 1 35 1 m9t06_03_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev34_20 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
