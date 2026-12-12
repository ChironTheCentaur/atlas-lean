/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A17aCore

/-!
# Mixed Odd Chunk 0 for `[0.5105,0.512]x[1.23,1.235]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `m5a_17a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_17a_od0_0 :
    m5a_17a_odBoxOk 0
      ⟨48, 49, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_1 :
    m5a_17a_odBoxOk 0
      ⟨49, 51, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_2 :
    m5a_17a_odBoxOk 0
      ⟨51, 53, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_3 :
    m5a_17a_odBoxOk 0
      ⟨53, 55, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_4 :
    m5a_17a_odBoxOk 0
      ⟨55, 57, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_5 :
    m5a_17a_odBoxOk 0
      ⟨57, 61, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_6 :
    m5a_17a_odBoxOk 0
      ⟨61, 65, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_7 :
    m5a_17a_odBoxOk 0
      ⟨65, 69, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_8 :
    m5a_17a_odBoxOk 0
      ⟨69, 73, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_9 :
    m5a_17a_odBoxOk 0
      ⟨73, 77, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_10 :
    m5a_17a_odBoxOk 0
      ⟨77, 81, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_11 :
    m5a_17a_odBoxOk 0
      ⟨81, 85, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_12 :
    m5a_17a_odBoxOk 0
      ⟨85, 89, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_13 :
    m5a_17a_odBoxOk 0
      ⟨89, 93, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_14 :
    m5a_17a_odBoxOk 0
      ⟨93, 97, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_15 :
    m5a_17a_odBoxOk 0
      ⟨97, 101, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_16 :
    m5a_17a_odBoxOk 0
      ⟨101, 105, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_17 :
    m5a_17a_odBoxOk 0
      ⟨105, 109, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_18 :
    m5a_17a_odBoxOk 0
      ⟨109, 113, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_19 :
    m5a_17a_odBoxOk 0
      ⟨113, 121, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_20 :
    m5a_17a_odBoxOk 0
      ⟨121, 129, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_21 :
    m5a_17a_odBoxOk 0
      ⟨129, 137, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_22 :
    m5a_17a_odBoxOk 0
      ⟨137, 145, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_23 :
    m5a_17a_odBoxOk 0
      ⟨145, 153, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_24 :
    m5a_17a_odBoxOk 0
      ⟨153, 161, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_25 :
    m5a_17a_odBoxOk 0
      ⟨161, 169, 16, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_26 :
    m5a_17a_odBoxOk 0
      ⟨169, 177, 16, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_27 :
    m5a_17a_odBoxOk 0
      ⟨177, 193, 16, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_28 :
    m5a_17a_odBoxOk 0
      ⟨193, 209, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_29 :
    m5a_17a_odBoxOk 0
      ⟨209, 225, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_30 :
    m5a_17a_odBoxOk 0
      ⟨225, 241, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_31 :
    m5a_17a_odBoxOk 0
      ⟨241, 257, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_32 :
    m5a_17a_odBoxOk 0
      ⟨257, 273, 16, 24, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_33 :
    m5a_17a_odBoxOk 0
      ⟨273, 289, 16, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_34 :
    m5a_17a_odBoxOk 0
      ⟨289, 305, 16, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_35 :
    m5a_17a_odBoxOk 0
      ⟨305, 321, 16, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_36 :
    m5a_17a_odBoxOk 0
      ⟨321, 353, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_37 :
    m5a_17a_odBoxOk 0
      ⟨353, 385, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_38 :
    m5a_17a_odBoxOk 0
      ⟨385, 417, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_39 :
    m5a_17a_odBoxOk 0
      ⟨417, 449, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_40 :
    m5a_17a_odBoxOk 0
      ⟨449, 481, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_41 :
    m5a_17a_odBoxOk 0
      ⟨481, 513, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_42 :
    m5a_17a_odBoxOk 0
      ⟨513, 545, 16, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_43 :
    m5a_17a_odBoxOk 0
      ⟨545, 577, 16, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od0_44 :
    m5a_17a_odBoxOk 0
      ⟨577, 640, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m5a_17a_od0_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17a_pPos m5a_17a_pNeg m5a_17a_pPosCol m5a_17a_pNegCol
      1021 1024 2460 2470 2000 0
      40 1 3 1 m5a_17a_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od0_44 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
