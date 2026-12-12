/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A14bCore

/-!
# Mixed Odd Chunk 8 for `[0.515,0.516]x[1.2725,1.275]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m8a_14b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_14b_od8_0 :
    m8a_14b_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_1 :
    m8a_14b_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_2 :
    m8a_14b_odBoxOk 8
      ⟨74, 75, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_3 :
    m8a_14b_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_4 :
    m8a_14b_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_5 :
    m8a_14b_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_6 :
    m8a_14b_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_7 :
    m8a_14b_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_8 :
    m8a_14b_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_9 :
    m8a_14b_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_10 :
    m8a_14b_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_11 :
    m8a_14b_odBoxOk 8
      ⟨158, 159, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_12 :
    m8a_14b_odBoxOk 8
      ⟨159, 160, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_13 :
    m8a_14b_odBoxOk 8
      ⟨160, 161, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_14 :
    m8a_14b_odBoxOk 8
      ⟨161, 163, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_15 :
    m8a_14b_odBoxOk 8
      ⟨163, 165, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_16 :
    m8a_14b_odBoxOk 8
      ⟨165, 167, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_17 :
    m8a_14b_odBoxOk 8
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_18 :
    m8a_14b_odBoxOk 8
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_19 :
    m8a_14b_odBoxOk 8
      ⟨171, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_20 :
    m8a_14b_odBoxOk 8
      ⟨173, 177, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_21 :
    m8a_14b_odBoxOk 8
      ⟨177, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_22 :
    m8a_14b_odBoxOk 8
      ⟨181, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_23 :
    m8a_14b_odBoxOk 8
      ⟨185, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_24 :
    m8a_14b_odBoxOk 8
      ⟨189, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_25 :
    m8a_14b_odBoxOk 8
      ⟨193, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_26 :
    m8a_14b_odBoxOk 8
      ⟨197, 205, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_27 :
    m8a_14b_odBoxOk 8
      ⟨205, 213, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_28 :
    m8a_14b_odBoxOk 8
      ⟨213, 221, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_29 :
    m8a_14b_odBoxOk 8
      ⟨221, 229, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_30 :
    m8a_14b_odBoxOk 8
      ⟨229, 237, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_31 :
    m8a_14b_odBoxOk 8
      ⟨237, 245, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_32 :
    m8a_14b_odBoxOk 8
      ⟨245, 253, 16, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_33 :
    m8a_14b_odBoxOk 8
      ⟨253, 269, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_34 :
    m8a_14b_odBoxOk 8
      ⟨269, 285, 16, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_35 :
    m8a_14b_odBoxOk 8
      ⟨285, 301, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_36 :
    m8a_14b_odBoxOk 8
      ⟨301, 317, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_37 :
    m8a_14b_odBoxOk 8
      ⟨317, 333, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_38 :
    m8a_14b_odBoxOk 8
      ⟨333, 349, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_39 :
    m8a_14b_odBoxOk 8
      ⟨349, 381, 16, 27, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_40 :
    m8a_14b_odBoxOk 8
      ⟨381, 413, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_41 :
    m8a_14b_odBoxOk 8
      ⟨413, 445, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_42 :
    m8a_14b_odBoxOk 8
      ⟨445, 477, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_43 :
    m8a_14b_odBoxOk 8
      ⟨477, 509, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_44 :
    m8a_14b_odBoxOk 8
      ⟨509, 541, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_45 :
    m8a_14b_odBoxOk 8
      ⟨541, 573, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_46 :
    m8a_14b_odBoxOk 8
      ⟨573, 637, 16, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_47 :
    m8a_14b_odBoxOk 8
      ⟨637, 701, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_48 :
    m8a_14b_odBoxOk 8
      ⟨701, 765, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14b_od8_49 :
    m8a_14b_odBoxOk 8
      ⟨765, 768, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8a_14b_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_14b_pPos m8a_14b_pNeg m8a_14b_pPosCol m8a_14b_pNegCol
      1030 1032 2545 2550 2000 8
      48 1 9 1 m8a_14b_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14b_od8_49 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
