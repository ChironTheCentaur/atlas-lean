/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06baEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06baEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06baEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06baEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06baEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06baEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06baEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06baEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06baEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06baEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06baEven10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06baEven11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06baEven12

/-!
# Mixed Even (Final) for `[0.5165,0.51675]x[1.377,1.3775]` (`P46-C2b-7`)

Even spins `ℓ ∈ [40..46]` for `m9sc_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_06ba_ev40_0 :
    m9sc_06ba_evBoxOk 40 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev40_1 :
    m9sc_06ba_evBoxOk 40 ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev40_2 :
    m9sc_06ba_evBoxOk 40 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev40_3 :
    m9sc_06ba_evBoxOk 40 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev40_4 :
    m9sc_06ba_evBoxOk 40 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev40_5 :
    m9sc_06ba_evBoxOk 40 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev40_6 :
    m9sc_06ba_evBoxOk 40 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev40_7 :
    m9sc_06ba_evBoxOk 40 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06ba_m11 m9sc_06ba_m12 m9sc_06ba_m22
      m9sc_06ba_m11Col m9sc_06ba_m12Col m9sc_06ba_m22Col
      m9sc_06ba_hsI m9sc_06ba_hσI m9sc_06ba_heI
      40 48 1 41 1 m9sc_06ba_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev40_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev40_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9sc_06ba_ev42_0 :
    m9sc_06ba_evBoxOk 42 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev42_1 :
    m9sc_06ba_evBoxOk 42 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev42_2 :
    m9sc_06ba_evBoxOk 42 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev42_3 :
    m9sc_06ba_evBoxOk 42 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev42_4 :
    m9sc_06ba_evBoxOk 42 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev42_5 :
    m9sc_06ba_evBoxOk 42 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06ba_m11 m9sc_06ba_m12 m9sc_06ba_m22
      m9sc_06ba_m11Col m9sc_06ba_m12Col m9sc_06ba_m22Col
      m9sc_06ba_hsI m9sc_06ba_hσI m9sc_06ba_heI
      42 48 1 43 1 m9sc_06ba_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev42_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev42_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9sc_06ba_ev44_0 :
    m9sc_06ba_evBoxOk 44 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev44_1 :
    m9sc_06ba_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev44_2 :
    m9sc_06ba_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06ba_m11 m9sc_06ba_m12 m9sc_06ba_m22
      m9sc_06ba_m11Col m9sc_06ba_m12Col m9sc_06ba_m22Col
      m9sc_06ba_hsI m9sc_06ba_hσI m9sc_06ba_heI
      44 48 1 45 1 m9sc_06ba_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9sc_06ba_ev46_0 :
    m9sc_06ba_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06ba_m11 m9sc_06ba_m12 m9sc_06ba_m22
      m9sc_06ba_m11Col m9sc_06ba_m12Col m9sc_06ba_m22Col
      m9sc_06ba_hsI m9sc_06ba_hσI m9sc_06ba_heI
      46 48 1 47 1 m9sc_06ba_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m9sc_06ba_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m9sc_06ba_m11 m9sc_06ba_m12 m9sc_06ba_m22
      m9sc_06ba_m11Col m9sc_06ba_m12Col m9sc_06ba_m22Col
      2066 2067 5508 5510 4000
      48 1 m9sc_06ba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m9sc_06ba_ev0_ok
  | 1 => exact m9sc_06ba_ev2_ok
  | 2 => exact m9sc_06ba_ev4_ok
  | 3 => exact m9sc_06ba_ev6_ok
  | 4 => exact m9sc_06ba_ev8_ok
  | 5 => exact m9sc_06ba_ev10_ok
  | 6 => exact m9sc_06ba_ev12_ok
  | 7 => exact m9sc_06ba_ev14_ok
  | 8 => exact m9sc_06ba_ev16_ok
  | 9 => exact m9sc_06ba_ev18_ok
  | 10 => exact m9sc_06ba_ev20_ok
  | 11 => exact m9sc_06ba_ev22_ok
  | 12 => exact m9sc_06ba_ev24_ok
  | 13 => exact m9sc_06ba_ev26_ok
  | 14 => exact m9sc_06ba_ev28_ok
  | 15 => exact m9sc_06ba_ev30_ok
  | 16 => exact m9sc_06ba_ev32_ok
  | 17 => exact m9sc_06ba_ev34_ok
  | 18 => exact m9sc_06ba_ev36_ok
  | 19 => exact m9sc_06ba_ev38_ok
  | 20 => exact m9sc_06ba_ev40_ok
  | 21 => exact m9sc_06ba_ev42_ok
  | 22 => exact m9sc_06ba_ev44_ok
  | 23 => exact m9sc_06ba_ev46_ok
  | _ + 24 => simp [m9sc_06ba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
