/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap05bbCore

/-!
# Mixed Odd Continuum Chunk 4 for `[0.501875, 0.5030] x [1.147375, 1.1500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `lm1Cap05bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Cap05bb_od4_0 :
    lm1Cap05bb_odBoxOk 4 ⟨40, 41, 8, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_1 :
    lm1Cap05bb_odBoxOk 4 ⟨41, 42, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_2 :
    lm1Cap05bb_odBoxOk 4 ⟨42, 43, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_3 :
    lm1Cap05bb_odBoxOk 4 ⟨43, 44, 8, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_4 :
    lm1Cap05bb_odBoxOk 4 ⟨88, 89, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_5 :
    lm1Cap05bb_odBoxOk 4 ⟨89, 90, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_6 :
    lm1Cap05bb_odBoxOk 4 ⟨90, 91, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_7 :
    lm1Cap05bb_odBoxOk 4 ⟨91, 92, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_8 :
    lm1Cap05bb_odBoxOk 4 ⟨92, 93, 16, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_9 :
    lm1Cap05bb_odBoxOk 4 ⟨186, 187, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_10 :
    lm1Cap05bb_odBoxOk 4 ⟨187, 188, 32, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_11 :
    lm1Cap05bb_odBoxOk 4 ⟨188, 189, 32, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_12 :
    lm1Cap05bb_odBoxOk 4 ⟨189, 190, 32, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_13 :
    lm1Cap05bb_odBoxOk 4 ⟨190, 191, 32, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_14 :
    lm1Cap05bb_odBoxOk 4 ⟨191, 192, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_15 :
    lm1Cap05bb_odBoxOk 4 ⟨96, 97, 16, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_16 :
    lm1Cap05bb_odBoxOk 4 ⟨97, 98, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_17 :
    lm1Cap05bb_odBoxOk 4 ⟨98, 99, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_18 :
    lm1Cap05bb_odBoxOk 4 ⟨99, 101, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_19 :
    lm1Cap05bb_odBoxOk 4 ⟨101, 103, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_20 :
    lm1Cap05bb_odBoxOk 4 ⟨103, 105, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_21 :
    lm1Cap05bb_odBoxOk 4 ⟨105, 107, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_22 :
    lm1Cap05bb_odBoxOk 4 ⟨107, 111, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_23 :
    lm1Cap05bb_odBoxOk 4 ⟨111, 115, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_24 :
    lm1Cap05bb_odBoxOk 4 ⟨115, 119, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_25 :
    lm1Cap05bb_odBoxOk 4 ⟨119, 123, 16, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_26 :
    lm1Cap05bb_odBoxOk 4 ⟨123, 127, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_27 :
    lm1Cap05bb_odBoxOk 4 ⟨127, 135, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_28 :
    lm1Cap05bb_odBoxOk 4 ⟨135, 143, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_29 :
    lm1Cap05bb_odBoxOk 4 ⟨143, 151, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_30 :
    lm1Cap05bb_odBoxOk 4 ⟨151, 159, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_31 :
    lm1Cap05bb_odBoxOk 4 ⟨159, 167, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_32 :
    lm1Cap05bb_odBoxOk 4 ⟨167, 175, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_33 :
    lm1Cap05bb_odBoxOk 4 ⟨175, 183, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_34 :
    lm1Cap05bb_odBoxOk 4 ⟨183, 199, 16, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_35 :
    lm1Cap05bb_odBoxOk 4 ⟨199, 215, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_36 :
    lm1Cap05bb_odBoxOk 4 ⟨215, 231, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_37 :
    lm1Cap05bb_odBoxOk 4 ⟨231, 247, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_38 :
    lm1Cap05bb_odBoxOk 4 ⟨247, 263, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_39 :
    lm1Cap05bb_odBoxOk 4 ⟨263, 279, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_40 :
    lm1Cap05bb_odBoxOk 4 ⟨279, 295, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_41 :
    lm1Cap05bb_odBoxOk 4 ⟨295, 311, 16, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_42 :
    lm1Cap05bb_odBoxOk 4 ⟨311, 327, 16, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_43 :
    lm1Cap05bb_odBoxOk 4 ⟨327, 359, 16, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_44 :
    lm1Cap05bb_odBoxOk 4 ⟨359, 391, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_45 :
    lm1Cap05bb_odBoxOk 4 ⟨391, 423, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_46 :
    lm1Cap05bb_odBoxOk 4 ⟨423, 455, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_47 :
    lm1Cap05bb_odBoxOk 4 ⟨455, 487, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_48 :
    lm1Cap05bb_odBoxOk 4 ⟨487, 519, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_49 :
    lm1Cap05bb_odBoxOk 4 ⟨519, 551, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_50 :
    lm1Cap05bb_odBoxOk 4 ⟨551, 583, 16, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od4_51 :
    lm1Cap05bb_odBoxOk 4 ⟨583, 640, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 4
      40 1 5 1 lm1Cap05bb_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od4_51 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
