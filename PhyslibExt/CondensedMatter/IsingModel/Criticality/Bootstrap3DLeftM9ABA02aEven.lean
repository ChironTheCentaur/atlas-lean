/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aEven10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aEven11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aEven12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aEven13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aEven14
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aEven15

/-!
# Mixed Even (Final) for `[0.515,0.5155]x[1.375625,1.377188]` (`P46-C2b-7`)

Even spins `ℓ ∈ [42..46]` for `m9aba_02a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_02a_ev42_0 :
    m9aba_02a_evBoxOk 42 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_02a_ev42_1 :
    m9aba_02a_evBoxOk 42 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_02a_ev42_2 :
    m9aba_02a_evBoxOk 42 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m9aba_02a_ev42_3 :
    m9aba_02a_evBoxOk 42 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m9aba_02a_ev42_4 :
    m9aba_02a_evBoxOk 42 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9aba_02a_ev42_5 :
    m9aba_02a_evBoxOk 42 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9aba_02a_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02a_m11 m9aba_02a_m12 m9aba_02a_m22
      m9aba_02a_m11Col m9aba_02a_m12Col m9aba_02a_m22Col
      m9aba_02a_hsI m9aba_02a_hσI m9aba_02a_heI
      42 48 1 43 1 m9aba_02a_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_ev42_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_ev42_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9aba_02a_ev44_0 :
    m9aba_02a_evBoxOk 44 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m9aba_02a_ev44_1 :
    m9aba_02a_evBoxOk 44 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m9aba_02a_ev44_2 :
    m9aba_02a_evBoxOk 44 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m9aba_02a_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02a_m11 m9aba_02a_m12 m9aba_02a_m22
      m9aba_02a_m11Col m9aba_02a_m12Col m9aba_02a_m22Col
      m9aba_02a_hsI m9aba_02a_hσI m9aba_02a_heI
      44 48 1 45 1 m9aba_02a_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9aba_02a_ev46_0 :
    m9aba_02a_evBoxOk 46 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m9aba_02a_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02a_m11 m9aba_02a_m12 m9aba_02a_m22
      m9aba_02a_m11Col m9aba_02a_m12Col m9aba_02a_m22Col
      m9aba_02a_hsI m9aba_02a_hσI m9aba_02a_heI
      46 48 1 47 1 m9aba_02a_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m9aba_02a_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m9aba_02a_m11 m9aba_02a_m12 m9aba_02a_m22
      m9aba_02a_m11Col m9aba_02a_m12Col m9aba_02a_m22Col
      8240 8248 22010 22035 16000
      48 1 m9aba_02a_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m9aba_02a_ev0_ok
  | 1 => exact m9aba_02a_ev2_ok
  | 2 => exact m9aba_02a_ev4_ok
  | 3 => exact m9aba_02a_ev6_ok
  | 4 => exact m9aba_02a_ev8_ok
  | 5 => exact m9aba_02a_ev10_ok
  | 6 => exact m9aba_02a_ev12_ok
  | 7 => exact m9aba_02a_ev14_ok
  | 8 => exact m9aba_02a_ev16_ok
  | 9 => exact m9aba_02a_ev18_ok
  | 10 => exact m9aba_02a_ev20_ok
  | 11 => exact m9aba_02a_ev22_ok
  | 12 => exact m9aba_02a_ev24_ok
  | 13 => exact m9aba_02a_ev26_ok
  | 14 => exact m9aba_02a_ev28_ok
  | 15 => exact m9aba_02a_ev30_ok
  | 16 => exact m9aba_02a_ev32_ok
  | 17 => exact m9aba_02a_ev34_ok
  | 18 => exact m9aba_02a_ev36_ok
  | 19 => exact m9aba_02a_ev38_ok
  | 20 => exact m9aba_02a_ev40_ok
  | 21 => exact m9aba_02a_ev42_ok
  | 22 => exact m9aba_02a_ev44_ok
  | 23 => exact m9aba_02a_ev46_ok
  | _ + 24 => simp [m9aba_02a_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
