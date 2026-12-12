/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A09bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A09bEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A09bEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A09bEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A09bEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A09bEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A09bEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A09bEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A09bEven7

/-!
# Mixed Even (Final) for `[0.5105,0.512]x[1.155,1.16]` (`P46-C2b-7`)

Even spins `ℓ ∈ [32..38]` for `m5a_09b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_09b_ev32_0 :
    m5a_09b_evBoxOk 32 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev32_1 :
    m5a_09b_evBoxOk 32 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev32_2 :
    m5a_09b_evBoxOk 32 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev32_3 :
    m5a_09b_evBoxOk 32 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev32_4 :
    m5a_09b_evBoxOk 32 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev32_5 :
    m5a_09b_evBoxOk 32 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev32_6 :
    m5a_09b_evBoxOk 32 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev32_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_09b_m11 m5a_09b_m12 m5a_09b_m22
      m5a_09b_m11Col m5a_09b_m12Col m5a_09b_m22Col
      m5a_09b_hsI m5a_09b_hσI m5a_09b_heI
      32 40 1 33 1 m5a_09b_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev32_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_09b_ev34_0 :
    m5a_09b_evBoxOk 34 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev34_1 :
    m5a_09b_evBoxOk 34 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev34_2 :
    m5a_09b_evBoxOk 34 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev34_3 :
    m5a_09b_evBoxOk 34 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev34_4 :
    m5a_09b_evBoxOk 34 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev34_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_09b_m11 m5a_09b_m12 m5a_09b_m22
      m5a_09b_m11Col m5a_09b_m12Col m5a_09b_m22Col
      m5a_09b_hsI m5a_09b_hσI m5a_09b_heI
      34 40 1 35 1 m5a_09b_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev34_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_09b_ev36_0 :
    m5a_09b_evBoxOk 36 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev36_1 :
    m5a_09b_evBoxOk 36 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev36_2 :
    m5a_09b_evBoxOk 36 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev36_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_09b_m11 m5a_09b_m12 m5a_09b_m22
      m5a_09b_m11Col m5a_09b_m12Col m5a_09b_m22Col
      m5a_09b_hsI m5a_09b_hσI m5a_09b_heI
      36 40 1 37 1 m5a_09b_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev36_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_09b_ev38_0 :
    m5a_09b_evBoxOk 38 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev38_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_09b_m11 m5a_09b_m12 m5a_09b_m22
      m5a_09b_m11Col m5a_09b_m12Col m5a_09b_m22Col
      m5a_09b_hsI m5a_09b_hσI m5a_09b_heI
      38 40 1 39 1 m5a_09b_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev38_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m5a_09b_even_ok :
    checkEvenContinuumFast s25_scale 9 s25_sqrt2I
      m5a_09b_m11 m5a_09b_m12 m5a_09b_m22
      m5a_09b_m11Col m5a_09b_m12Col m5a_09b_m22Col
      1021 1024 2310 2320 2000
      40 1 m5a_09b_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m5a_09b_ev0_ok
  | 1 => exact m5a_09b_ev2_ok
  | 2 => exact m5a_09b_ev4_ok
  | 3 => exact m5a_09b_ev6_ok
  | 4 => exact m5a_09b_ev8_ok
  | 5 => exact m5a_09b_ev10_ok
  | 6 => exact m5a_09b_ev12_ok
  | 7 => exact m5a_09b_ev14_ok
  | 8 => exact m5a_09b_ev16_ok
  | 9 => exact m5a_09b_ev18_ok
  | 10 => exact m5a_09b_ev20_ok
  | 11 => exact m5a_09b_ev22_ok
  | 12 => exact m5a_09b_ev24_ok
  | 13 => exact m5a_09b_ev26_ok
  | 14 => exact m5a_09b_ev28_ok
  | 15 => exact m5a_09b_ev30_ok
  | 16 => exact m5a_09b_ev32_ok
  | 17 => exact m5a_09b_ev34_ok
  | 18 => exact m5a_09b_ev36_ok
  | 19 => exact m5a_09b_ev38_ok
  | _ + 20 => simp [m5a_09b_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
