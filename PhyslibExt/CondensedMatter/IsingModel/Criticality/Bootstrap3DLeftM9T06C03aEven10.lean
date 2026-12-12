/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06C03aCore

/-!
# Mixed Even Chunk 10 for `[0.516938,0.516969]x[1.396437,1.3965]` (`P46-C2b-7`)

Even spins `ℓ ∈ [22..28]` for `m9t06c_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06c_03a_ev22_0 :
    m9t06c_03a_evBoxOk 22 ⟨92, 93, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_1 :
    m9t06c_03a_evBoxOk 22 ⟨93, 94, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_2 :
    m9t06c_03a_evBoxOk 22 ⟨94, 95, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_3 :
    m9t06c_03a_evBoxOk 22 ⟨95, 96, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_4 :
    m9t06c_03a_evBoxOk 22 ⟨96, 97, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_5 :
    m9t06c_03a_evBoxOk 22 ⟨97, 98, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_6 :
    m9t06c_03a_evBoxOk 22 ⟨98, 99, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_7 :
    m9t06c_03a_evBoxOk 22 ⟨99, 100, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_8 :
    m9t06c_03a_evBoxOk 22 ⟨100, 101, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_9 :
    m9t06c_03a_evBoxOk 22 ⟨101, 102, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_10 :
    m9t06c_03a_evBoxOk 22 ⟨102, 103, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_11 :
    m9t06c_03a_evBoxOk 22 ⟨103, 104, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_12 :
    m9t06c_03a_evBoxOk 22 ⟨104, 105, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_13 :
    m9t06c_03a_evBoxOk 22 ⟨105, 106, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_14 :
    m9t06c_03a_evBoxOk 22 ⟨106, 107, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_15 :
    m9t06c_03a_evBoxOk 22 ⟨107, 108, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_16 :
    m9t06c_03a_evBoxOk 22 ⟨54, 55, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_17 :
    m9t06c_03a_evBoxOk 22 ⟨55, 56, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_18 :
    m9t06c_03a_evBoxOk 22 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_19 :
    m9t06c_03a_evBoxOk 22 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_20 :
    m9t06c_03a_evBoxOk 22 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_21 :
    m9t06c_03a_evBoxOk 22 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_22 :
    m9t06c_03a_evBoxOk 22 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_23 :
    m9t06c_03a_evBoxOk 22 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_24 :
    m9t06c_03a_evBoxOk 22 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_25 :
    m9t06c_03a_evBoxOk 22 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_26 :
    m9t06c_03a_evBoxOk 22 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_27 :
    m9t06c_03a_evBoxOk 22 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_28 :
    m9t06c_03a_evBoxOk 22 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_29 :
    m9t06c_03a_evBoxOk 22 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_30 :
    m9t06c_03a_evBoxOk 22 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_31 :
    m9t06c_03a_evBoxOk 22 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_32 :
    m9t06c_03a_evBoxOk 22 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_33 :
    m9t06c_03a_evBoxOk 22 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_34 :
    m9t06c_03a_evBoxOk 22 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_35 :
    m9t06c_03a_evBoxOk 22 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_36 :
    m9t06c_03a_evBoxOk 22 ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_37 :
    m9t06c_03a_evBoxOk 22 ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_38 :
    m9t06c_03a_evBoxOk 22 ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_39 :
    m9t06c_03a_evBoxOk 22 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_40 :
    m9t06c_03a_evBoxOk 22 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_41 :
    m9t06c_03a_evBoxOk 22 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_42 :
    m9t06c_03a_evBoxOk 22 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_43 :
    m9t06c_03a_evBoxOk 22 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_44 :
    m9t06c_03a_evBoxOk 22 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_45 :
    m9t06c_03a_evBoxOk 22 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev22_46 :
    m9t06c_03a_evBoxOk 22 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t06c_03a_ev22_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03a_m11 m9t06c_03a_m12 m9t06c_03a_m22
      m9t06c_03a_m11Col m9t06c_03a_m12Col m9t06c_03a_m22Col
      m9t06c_03a_hsI m9t06c_03a_hσI m9t06c_03a_heI
      22 48 1 23 1 m9t06c_03a_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev22_46 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t06c_03a_ev24_0 :
    m9t06c_03a_evBoxOk 24 ⟨100, 101, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_1 :
    m9t06c_03a_evBoxOk 24 ⟨101, 102, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_2 :
    m9t06c_03a_evBoxOk 24 ⟨102, 103, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_3 :
    m9t06c_03a_evBoxOk 24 ⟨103, 104, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_4 :
    m9t06c_03a_evBoxOk 24 ⟨104, 105, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_5 :
    m9t06c_03a_evBoxOk 24 ⟨105, 106, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_6 :
    m9t06c_03a_evBoxOk 24 ⟨106, 107, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_7 :
    m9t06c_03a_evBoxOk 24 ⟨107, 108, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_8 :
    m9t06c_03a_evBoxOk 24 ⟨108, 109, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_9 :
    m9t06c_03a_evBoxOk 24 ⟨109, 110, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_10 :
    m9t06c_03a_evBoxOk 24 ⟨110, 111, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_11 :
    m9t06c_03a_evBoxOk 24 ⟨111, 112, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_12 :
    m9t06c_03a_evBoxOk 24 ⟨112, 113, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_13 :
    m9t06c_03a_evBoxOk 24 ⟨113, 114, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_14 :
    m9t06c_03a_evBoxOk 24 ⟨57, 58, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_15 :
    m9t06c_03a_evBoxOk 24 ⟨58, 59, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_16 :
    m9t06c_03a_evBoxOk 24 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_17 :
    m9t06c_03a_evBoxOk 24 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_18 :
    m9t06c_03a_evBoxOk 24 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_19 :
    m9t06c_03a_evBoxOk 24 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_20 :
    m9t06c_03a_evBoxOk 24 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_21 :
    m9t06c_03a_evBoxOk 24 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_22 :
    m9t06c_03a_evBoxOk 24 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_23 :
    m9t06c_03a_evBoxOk 24 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_24 :
    m9t06c_03a_evBoxOk 24 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_25 :
    m9t06c_03a_evBoxOk 24 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_26 :
    m9t06c_03a_evBoxOk 24 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_27 :
    m9t06c_03a_evBoxOk 24 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_28 :
    m9t06c_03a_evBoxOk 24 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_29 :
    m9t06c_03a_evBoxOk 24 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_30 :
    m9t06c_03a_evBoxOk 24 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_31 :
    m9t06c_03a_evBoxOk 24 ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_32 :
    m9t06c_03a_evBoxOk 24 ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_33 :
    m9t06c_03a_evBoxOk 24 ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_34 :
    m9t06c_03a_evBoxOk 24 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_35 :
    m9t06c_03a_evBoxOk 24 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_36 :
    m9t06c_03a_evBoxOk 24 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_37 :
    m9t06c_03a_evBoxOk 24 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_38 :
    m9t06c_03a_evBoxOk 24 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_39 :
    m9t06c_03a_evBoxOk 24 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_40 :
    m9t06c_03a_evBoxOk 24 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev24_41 :
    m9t06c_03a_evBoxOk 24 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t06c_03a_ev24_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03a_m11 m9t06c_03a_m12 m9t06c_03a_m22
      m9t06c_03a_m11Col m9t06c_03a_m12Col m9t06c_03a_m22Col
      m9t06c_03a_hsI m9t06c_03a_hσI m9t06c_03a_heI
      24 48 1 25 1 m9t06c_03a_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev24_41 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t06c_03a_ev26_0 :
    m9t06c_03a_evBoxOk 26 ⟨108, 109, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_1 :
    m9t06c_03a_evBoxOk 26 ⟨109, 110, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_2 :
    m9t06c_03a_evBoxOk 26 ⟨110, 111, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_3 :
    m9t06c_03a_evBoxOk 26 ⟨111, 112, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_4 :
    m9t06c_03a_evBoxOk 26 ⟨112, 113, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_5 :
    m9t06c_03a_evBoxOk 26 ⟨113, 114, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_6 :
    m9t06c_03a_evBoxOk 26 ⟨114, 115, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_7 :
    m9t06c_03a_evBoxOk 26 ⟨115, 116, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_8 :
    m9t06c_03a_evBoxOk 26 ⟨116, 117, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_9 :
    m9t06c_03a_evBoxOk 26 ⟨117, 118, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_10 :
    m9t06c_03a_evBoxOk 26 ⟨118, 119, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_11 :
    m9t06c_03a_evBoxOk 26 ⟨119, 120, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_12 :
    m9t06c_03a_evBoxOk 26 ⟨60, 61, 2, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_13 :
    m9t06c_03a_evBoxOk 26 ⟨61, 62, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_14 :
    m9t06c_03a_evBoxOk 26 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_15 :
    m9t06c_03a_evBoxOk 26 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_16 :
    m9t06c_03a_evBoxOk 26 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_17 :
    m9t06c_03a_evBoxOk 26 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_18 :
    m9t06c_03a_evBoxOk 26 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_19 :
    m9t06c_03a_evBoxOk 26 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_20 :
    m9t06c_03a_evBoxOk 26 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_21 :
    m9t06c_03a_evBoxOk 26 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_22 :
    m9t06c_03a_evBoxOk 26 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_23 :
    m9t06c_03a_evBoxOk 26 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_24 :
    m9t06c_03a_evBoxOk 26 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_25 :
    m9t06c_03a_evBoxOk 26 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_26 :
    m9t06c_03a_evBoxOk 26 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_27 :
    m9t06c_03a_evBoxOk 26 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_28 :
    m9t06c_03a_evBoxOk 26 ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_29 :
    m9t06c_03a_evBoxOk 26 ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_30 :
    m9t06c_03a_evBoxOk 26 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_31 :
    m9t06c_03a_evBoxOk 26 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_32 :
    m9t06c_03a_evBoxOk 26 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_33 :
    m9t06c_03a_evBoxOk 26 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_34 :
    m9t06c_03a_evBoxOk 26 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_35 :
    m9t06c_03a_evBoxOk 26 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_36 :
    m9t06c_03a_evBoxOk 26 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev26_37 :
    m9t06c_03a_evBoxOk 26 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t06c_03a_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03a_m11 m9t06c_03a_m12 m9t06c_03a_m22
      m9t06c_03a_m11Col m9t06c_03a_m12Col m9t06c_03a_m22Col
      m9t06c_03a_hsI m9t06c_03a_hσI m9t06c_03a_heI
      26 48 1 27 1 m9t06c_03a_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev26_37 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t06c_03a_ev28_0 :
    m9t06c_03a_evBoxOk 28 ⟨116, 117, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_1 :
    m9t06c_03a_evBoxOk 28 ⟨117, 118, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_2 :
    m9t06c_03a_evBoxOk 28 ⟨118, 119, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_3 :
    m9t06c_03a_evBoxOk 28 ⟨119, 120, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_4 :
    m9t06c_03a_evBoxOk 28 ⟨120, 121, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_5 :
    m9t06c_03a_evBoxOk 28 ⟨121, 122, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_6 :
    m9t06c_03a_evBoxOk 28 ⟨122, 123, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_7 :
    m9t06c_03a_evBoxOk 28 ⟨123, 124, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_8 :
    m9t06c_03a_evBoxOk 28 ⟨124, 125, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_9 :
    m9t06c_03a_evBoxOk 28 ⟨125, 126, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_10 :
    m9t06c_03a_evBoxOk 28 ⟨126, 127, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_11 :
    m9t06c_03a_evBoxOk 28 ⟨127, 129, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_12 :
    m9t06c_03a_evBoxOk 28 ⟨129, 131, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_13 :
    m9t06c_03a_evBoxOk 28 ⟨131, 133, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_14 :
    m9t06c_03a_evBoxOk 28 ⟨133, 135, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_15 :
    m9t06c_03a_evBoxOk 28 ⟨135, 137, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_16 :
    m9t06c_03a_evBoxOk 28 ⟨137, 139, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_17 :
    m9t06c_03a_evBoxOk 28 ⟨139, 141, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_18 :
    m9t06c_03a_evBoxOk 28 ⟨141, 143, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_19 :
    m9t06c_03a_evBoxOk 28 ⟨143, 145, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_20 :
    m9t06c_03a_evBoxOk 28 ⟨145, 147, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_21 :
    m9t06c_03a_evBoxOk 28 ⟨147, 149, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_22 :
    m9t06c_03a_evBoxOk 28 ⟨149, 151, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_23 :
    m9t06c_03a_evBoxOk 28 ⟨151, 153, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_24 :
    m9t06c_03a_evBoxOk 28 ⟨153, 155, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_25 :
    m9t06c_03a_evBoxOk 28 ⟨155, 159, 4, 5, 5, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_26 :
    m9t06c_03a_evBoxOk 28 ⟨159, 163, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_27 :
    m9t06c_03a_evBoxOk 28 ⟨163, 167, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_28 :
    m9t06c_03a_evBoxOk 28 ⟨167, 171, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_29 :
    m9t06c_03a_evBoxOk 28 ⟨171, 175, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_30 :
    m9t06c_03a_evBoxOk 28 ⟨175, 179, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_31 :
    m9t06c_03a_evBoxOk 28 ⟨179, 183, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_32 :
    m9t06c_03a_evBoxOk 28 ⟨183, 187, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_ev28_33 :
    m9t06c_03a_evBoxOk 28 ⟨187, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t06c_03a_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03a_m11 m9t06c_03a_m12 m9t06c_03a_m22
      m9t06c_03a_m11Col m9t06c_03a_m12Col m9t06c_03a_m22Col
      m9t06c_03a_hsI m9t06c_03a_hσI m9t06c_03a_heI
      28 48 1 29 1 m9t06c_03a_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_ev28_33 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
