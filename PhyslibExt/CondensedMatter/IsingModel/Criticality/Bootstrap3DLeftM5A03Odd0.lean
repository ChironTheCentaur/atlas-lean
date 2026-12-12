/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A03Core

/-!
# Mixed Odd Chunk 0 for `[0.509,0.5105]x[1.18,1.19]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `m5a_03` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_03_od0_0 :
    m5a_03_odBoxOk 0
      ⟨48, 49, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_1 :
    m5a_03_odBoxOk 0
      ⟨49, 51, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_2 :
    m5a_03_odBoxOk 0
      ⟨51, 53, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_3 :
    m5a_03_odBoxOk 0
      ⟨53, 55, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_4 :
    m5a_03_odBoxOk 0
      ⟨55, 59, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_5 :
    m5a_03_odBoxOk 0
      ⟨59, 63, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_6 :
    m5a_03_odBoxOk 0
      ⟨63, 67, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_7 :
    m5a_03_odBoxOk 0
      ⟨67, 71, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_8 :
    m5a_03_odBoxOk 0
      ⟨71, 75, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_9 :
    m5a_03_odBoxOk 0
      ⟨75, 79, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_10 :
    m5a_03_odBoxOk 0
      ⟨79, 83, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_11 :
    m5a_03_odBoxOk 0
      ⟨83, 87, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_12 :
    m5a_03_odBoxOk 0
      ⟨87, 91, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_13 :
    m5a_03_odBoxOk 0
      ⟨91, 95, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_14 :
    m5a_03_odBoxOk 0
      ⟨95, 99, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_15 :
    m5a_03_odBoxOk 0
      ⟨99, 103, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_16 :
    m5a_03_odBoxOk 0
      ⟨103, 107, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_17 :
    m5a_03_odBoxOk 0
      ⟨107, 111, 16, 34, 4, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_18 :
    m5a_03_odBoxOk 0
      ⟨111, 119, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_19 :
    m5a_03_odBoxOk 0
      ⟨119, 127, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_20 :
    m5a_03_odBoxOk 0
      ⟨127, 135, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_21 :
    m5a_03_odBoxOk 0
      ⟨135, 143, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_22 :
    m5a_03_odBoxOk 0
      ⟨143, 151, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_23 :
    m5a_03_odBoxOk 0
      ⟨151, 159, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_24 :
    m5a_03_odBoxOk 0
      ⟨159, 167, 16, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_25 :
    m5a_03_odBoxOk 0
      ⟨167, 175, 16, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_26 :
    m5a_03_odBoxOk 0
      ⟨175, 191, 16, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_27 :
    m5a_03_odBoxOk 0
      ⟨191, 207, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_28 :
    m5a_03_odBoxOk 0
      ⟨207, 223, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_29 :
    m5a_03_odBoxOk 0
      ⟨223, 239, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_30 :
    m5a_03_odBoxOk 0
      ⟨239, 255, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_31 :
    m5a_03_odBoxOk 0
      ⟨255, 271, 16, 25, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_32 :
    m5a_03_odBoxOk 0
      ⟨271, 287, 16, 24, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_33 :
    m5a_03_odBoxOk 0
      ⟨287, 303, 16, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_34 :
    m5a_03_odBoxOk 0
      ⟨303, 319, 16, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_35 :
    m5a_03_odBoxOk 0
      ⟨319, 351, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_36 :
    m5a_03_odBoxOk 0
      ⟨351, 383, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_37 :
    m5a_03_odBoxOk 0
      ⟨383, 415, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_38 :
    m5a_03_odBoxOk 0
      ⟨415, 447, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_39 :
    m5a_03_odBoxOk 0
      ⟨447, 479, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_40 :
    m5a_03_odBoxOk 0
      ⟨479, 511, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_41 :
    m5a_03_odBoxOk 0
      ⟨511, 543, 16, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_42 :
    m5a_03_odBoxOk 0
      ⟨543, 575, 16, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_43 :
    m5a_03_odBoxOk 0
      ⟨575, 639, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_03_od0_44 :
    m5a_03_odBoxOk 0
      ⟨639, 640, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m5a_03_od0_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_03_pPos m5a_03_pNeg m5a_03_pPosCol m5a_03_pNegCol
      1018 1021 2360 2380 2000 0
      40 1 3 1 m5a_03_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_03_od0_44 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
