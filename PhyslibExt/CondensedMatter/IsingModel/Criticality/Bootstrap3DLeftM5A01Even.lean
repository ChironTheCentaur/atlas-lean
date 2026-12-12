/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A01Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A01Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A01Even1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A01Even2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A01Even3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A01Even4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A01Even5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A01Even6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A01Even7

/-!
# Mixed Even (Final) for `[0.509,0.5105]x[1.16,1.17]` (`P46-C2b-7`)

Even spins `ℓ ∈ [28..38]` for `m5a_01` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_01_ev28_0 :
    m5a_01_evBoxOk 28 ⟨29, 30, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev28_1 :
    m5a_01_evBoxOk 28 ⟨30, 31, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev28_2 :
    m5a_01_evBoxOk 28 ⟨31, 32, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev28_3 :
    m5a_01_evBoxOk 28 ⟨32, 33, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev28_4 :
    m5a_01_evBoxOk 28 ⟨66, 67, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev28_5 :
    m5a_01_evBoxOk 28 ⟨67, 68, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev28_6 :
    m5a_01_evBoxOk 28 ⟨68, 69, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev28_7 :
    m5a_01_evBoxOk 28 ⟨69, 70, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev28_8 :
    m5a_01_evBoxOk 28 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev28_9 :
    m5a_01_evBoxOk 28 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev28_10 :
    m5a_01_evBoxOk 28 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev28_11 :
    m5a_01_evBoxOk 28 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_01_ev28_12 :
    m5a_01_evBoxOk 28 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_01_ev28_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_01_m11 m5a_01_m12 m5a_01_m22
      m5a_01_m11Col m5a_01_m12Col m5a_01_m22Col
      m5a_01_hsI m5a_01_hσI m5a_01_heI
      28 40 1 29 1 m5a_01_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev28_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_01_ev30_0 :
    m5a_01_evBoxOk 30 ⟨31, 32, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev30_1 :
    m5a_01_evBoxOk 30 ⟨32, 33, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev30_2 :
    m5a_01_evBoxOk 30 ⟨33, 34, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev30_3 :
    m5a_01_evBoxOk 30 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev30_4 :
    m5a_01_evBoxOk 30 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev30_5 :
    m5a_01_evBoxOk 30 ⟨72, 73, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev30_6 :
    m5a_01_evBoxOk 30 ⟨73, 75, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev30_7 :
    m5a_01_evBoxOk 30 ⟨75, 77, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev30_8 :
    m5a_01_evBoxOk 30 ⟨154, 157, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev30_9 :
    m5a_01_evBoxOk 30 ⟨157, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_01_ev30_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_01_m11 m5a_01_m12 m5a_01_m22
      m5a_01_m11Col m5a_01_m12Col m5a_01_m22Col
      m5a_01_hsI m5a_01_hσI m5a_01_heI
      30 40 1 31 1 m5a_01_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev30_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_01_ev32_0 :
    m5a_01_evBoxOk 32 ⟨33, 34, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_01_ev32_1 :
    m5a_01_evBoxOk 32 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_01_ev32_2 :
    m5a_01_evBoxOk 32 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev32_3 :
    m5a_01_evBoxOk 32 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev32_4 :
    m5a_01_evBoxOk 32 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev32_5 :
    m5a_01_evBoxOk 32 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev32_6 :
    m5a_01_evBoxOk 32 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev32_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_01_m11 m5a_01_m12 m5a_01_m22
      m5a_01_m11Col m5a_01_m12Col m5a_01_m22Col
      m5a_01_hsI m5a_01_hσI m5a_01_heI
      32 40 1 33 1 m5a_01_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev32_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_01_ev34_0 :
    m5a_01_evBoxOk 34 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_01_ev34_1 :
    m5a_01_evBoxOk 34 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_01_ev34_2 :
    m5a_01_evBoxOk 34 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev34_3 :
    m5a_01_evBoxOk 34 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev34_4 :
    m5a_01_evBoxOk 34 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m5a_01_ev34_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_01_m11 m5a_01_m12 m5a_01_m22
      m5a_01_m11Col m5a_01_m12Col m5a_01_m22Col
      m5a_01_hsI m5a_01_hσI m5a_01_heI
      34 40 1 35 1 m5a_01_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev34_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_01_ev36_0 :
    m5a_01_evBoxOk 36 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_01_ev36_1 :
    m5a_01_evBoxOk 36 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_01_ev36_2 :
    m5a_01_evBoxOk 36 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_01_ev36_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_01_m11 m5a_01_m12 m5a_01_m22
      m5a_01_m11Col m5a_01_m12Col m5a_01_m22Col
      m5a_01_hsI m5a_01_hσI m5a_01_heI
      36 40 1 37 1 m5a_01_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev36_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_01_ev38_0 :
    m5a_01_evBoxOk 38 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_01_ev38_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_01_m11 m5a_01_m12 m5a_01_m22
      m5a_01_m11Col m5a_01_m12Col m5a_01_m22Col
      m5a_01_hsI m5a_01_hσI m5a_01_heI
      38 40 1 39 1 m5a_01_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_01_ev38_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m5a_01_even_ok :
    checkEvenContinuumFast s25_scale 9 s25_sqrt2I
      m5a_01_m11 m5a_01_m12 m5a_01_m22
      m5a_01_m11Col m5a_01_m12Col m5a_01_m22Col
      1018 1021 2320 2340 2000
      40 1 m5a_01_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m5a_01_ev0_ok
  | 1 => exact m5a_01_ev2_ok
  | 2 => exact m5a_01_ev4_ok
  | 3 => exact m5a_01_ev6_ok
  | 4 => exact m5a_01_ev8_ok
  | 5 => exact m5a_01_ev10_ok
  | 6 => exact m5a_01_ev12_ok
  | 7 => exact m5a_01_ev14_ok
  | 8 => exact m5a_01_ev16_ok
  | 9 => exact m5a_01_ev18_ok
  | 10 => exact m5a_01_ev20_ok
  | 11 => exact m5a_01_ev22_ok
  | 12 => exact m5a_01_ev24_ok
  | 13 => exact m5a_01_ev26_ok
  | 14 => exact m5a_01_ev28_ok
  | 15 => exact m5a_01_ev30_ok
  | 16 => exact m5a_01_ev32_ok
  | 17 => exact m5a_01_ev34_ok
  | 18 => exact m5a_01_ev36_ok
  | 19 => exact m5a_01_ev38_ok
  | _ + 20 => simp [m5a_01_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
