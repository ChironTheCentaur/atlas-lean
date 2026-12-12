/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi01bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi01bEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi01bEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi01bEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi01bEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi01bEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi01bEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi01bEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi01bEven7

/-!
# Mixed Even (Final) for `[0.506,0.5065]x[1.26625,1.27]` (`P46-C2b-7`)

Even spins `ℓ ∈ [36..38]` for `m4hi_01b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_01b_ev36_0 :
    m4hi_01b_evBoxOk 36 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev36_1 :
    m4hi_01b_evBoxOk 36 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev36_2 :
    m4hi_01b_evBoxOk 36 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev36_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01b_m11 m4hi_01b_m12 m4hi_01b_m22
      m4hi_01b_m11Col m4hi_01b_m12Col m4hi_01b_m22Col
      m4hi_01b_hsI m4hi_01b_hσI m4hi_01b_heI
      36 40 1 37 1 m4hi_01b_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev36_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m4hi_01b_ev38_0 :
    m4hi_01b_evBoxOk 38 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01b_ev38_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01b_m11 m4hi_01b_m12 m4hi_01b_m22
      m4hi_01b_m11Col m4hi_01b_m12Col m4hi_01b_m22Col
      m4hi_01b_hsI m4hi_01b_hσI m4hi_01b_heI
      38 40 1 39 1 m4hi_01b_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01b_ev38_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m4hi_01b_even_ok :
    checkEvenContinuumFast s25_scale 9 s25_sqrt2I
      m4hi_01b_m11 m4hi_01b_m12 m4hi_01b_m22
      m4hi_01b_m11Col m4hi_01b_m12Col m4hi_01b_m22Col
      2024 2026 5065 5080 4000
      40 1 m4hi_01b_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m4hi_01b_ev0_ok
  | 1 => exact m4hi_01b_ev2_ok
  | 2 => exact m4hi_01b_ev4_ok
  | 3 => exact m4hi_01b_ev6_ok
  | 4 => exact m4hi_01b_ev8_ok
  | 5 => exact m4hi_01b_ev10_ok
  | 6 => exact m4hi_01b_ev12_ok
  | 7 => exact m4hi_01b_ev14_ok
  | 8 => exact m4hi_01b_ev16_ok
  | 9 => exact m4hi_01b_ev18_ok
  | 10 => exact m4hi_01b_ev20_ok
  | 11 => exact m4hi_01b_ev22_ok
  | 12 => exact m4hi_01b_ev24_ok
  | 13 => exact m4hi_01b_ev26_ok
  | 14 => exact m4hi_01b_ev28_ok
  | 15 => exact m4hi_01b_ev30_ok
  | 16 => exact m4hi_01b_ev32_ok
  | 17 => exact m4hi_01b_ev34_ok
  | 18 => exact m4hi_01b_ev36_ok
  | 19 => exact m4hi_01b_ev38_ok
  | _ + 20 => simp [m4hi_01b_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
