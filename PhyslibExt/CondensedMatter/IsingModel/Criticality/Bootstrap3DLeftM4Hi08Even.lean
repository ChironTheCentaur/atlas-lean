/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi08Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi08Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi08Even1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi08Even2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi08Even3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi08Even4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi08Even5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi08Even6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi08Even7

/-!
# Mixed Even (Final) for `[0.508,0.5085]x[1.255,1.2625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [30..38]` for `m4hi_08` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_08_ev30_0 :
    m4hi_08_evBoxOk 30 ⟨31, 32, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev30_1 :
    m4hi_08_evBoxOk 30 ⟨32, 33, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev30_2 :
    m4hi_08_evBoxOk 30 ⟨66, 67, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev30_3 :
    m4hi_08_evBoxOk 30 ⟨67, 68, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev30_4 :
    m4hi_08_evBoxOk 30 ⟨68, 69, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev30_5 :
    m4hi_08_evBoxOk 30 ⟨69, 71, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev30_6 :
    m4hi_08_evBoxOk 30 ⟨71, 73, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev30_7 :
    m4hi_08_evBoxOk 30 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev30_8 :
    m4hi_08_evBoxOk 30 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev30_9 :
    m4hi_08_evBoxOk 30 ⟨77, 80, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev30_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_08_m11 m4hi_08_m12 m4hi_08_m22
      m4hi_08_m11Col m4hi_08_m12Col m4hi_08_m22Col
      m4hi_08_hsI m4hi_08_hσI m4hi_08_heI
      30 40 1 31 1 m4hi_08_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev30_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m4hi_08_ev32_0 :
    m4hi_08_evBoxOk 32 ⟨33, 34, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev32_1 :
    m4hi_08_evBoxOk 32 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev32_2 :
    m4hi_08_evBoxOk 32 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev32_3 :
    m4hi_08_evBoxOk 32 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev32_4 :
    m4hi_08_evBoxOk 32 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev32_5 :
    m4hi_08_evBoxOk 32 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev32_6 :
    m4hi_08_evBoxOk 32 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev32_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_08_m11 m4hi_08_m12 m4hi_08_m22
      m4hi_08_m11Col m4hi_08_m12Col m4hi_08_m22Col
      m4hi_08_hsI m4hi_08_hσI m4hi_08_heI
      32 40 1 33 1 m4hi_08_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev32_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m4hi_08_ev34_0 :
    m4hi_08_evBoxOk 34 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev34_1 :
    m4hi_08_evBoxOk 34 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev34_2 :
    m4hi_08_evBoxOk 34 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev34_3 :
    m4hi_08_evBoxOk 34 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev34_4 :
    m4hi_08_evBoxOk 34 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev34_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_08_m11 m4hi_08_m12 m4hi_08_m22
      m4hi_08_m11Col m4hi_08_m12Col m4hi_08_m22Col
      m4hi_08_hsI m4hi_08_hσI m4hi_08_heI
      34 40 1 35 1 m4hi_08_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev34_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m4hi_08_ev36_0 :
    m4hi_08_evBoxOk 36 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev36_1 :
    m4hi_08_evBoxOk 36 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev36_2 :
    m4hi_08_evBoxOk 36 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev36_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_08_m11 m4hi_08_m12 m4hi_08_m22
      m4hi_08_m11Col m4hi_08_m12Col m4hi_08_m22Col
      m4hi_08_hsI m4hi_08_hσI m4hi_08_heI
      36 40 1 37 1 m4hi_08_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev36_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m4hi_08_ev38_0 :
    m4hi_08_evBoxOk 38 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m4hi_08_ev38_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_08_m11 m4hi_08_m12 m4hi_08_m22
      m4hi_08_m11Col m4hi_08_m12Col m4hi_08_m22Col
      m4hi_08_hsI m4hi_08_hσI m4hi_08_heI
      38 40 1 39 1 m4hi_08_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_08_ev38_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m4hi_08_even_ok :
    checkEvenContinuumFast s25_scale 9 s25_sqrt2I
      m4hi_08_m11 m4hi_08_m12 m4hi_08_m22
      m4hi_08_m11Col m4hi_08_m12Col m4hi_08_m22Col
      1016 1017 2510 2525 2000
      40 1 m4hi_08_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m4hi_08_ev0_ok
  | 1 => exact m4hi_08_ev2_ok
  | 2 => exact m4hi_08_ev4_ok
  | 3 => exact m4hi_08_ev6_ok
  | 4 => exact m4hi_08_ev8_ok
  | 5 => exact m4hi_08_ev10_ok
  | 6 => exact m4hi_08_ev12_ok
  | 7 => exact m4hi_08_ev14_ok
  | 8 => exact m4hi_08_ev16_ok
  | 9 => exact m4hi_08_ev18_ok
  | 10 => exact m4hi_08_ev20_ok
  | 11 => exact m4hi_08_ev22_ok
  | 12 => exact m4hi_08_ev24_ok
  | 13 => exact m4hi_08_ev26_ok
  | 14 => exact m4hi_08_ev28_ok
  | 15 => exact m4hi_08_ev30_ok
  | 16 => exact m4hi_08_ev32_ok
  | 17 => exact m4hi_08_ev34_ok
  | 18 => exact m4hi_08_ev36_ok
  | 19 => exact m4hi_08_ev38_ok
  | _ + 20 => simp [m4hi_08_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
