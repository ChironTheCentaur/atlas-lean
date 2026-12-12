/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217bbCore

/-!
# Mixed Odd Continuum Chunk 4 for `[0.5045, 0.5060] x [1.186875, 1.1900]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `lm217bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm217bb_od4_0 :
    lm217bb_odBoxOk 4 ⟨40, 41, 8, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_1 :
    lm217bb_odBoxOk 4 ⟨41, 42, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_2 :
    lm217bb_odBoxOk 4 ⟨42, 43, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_3 :
    lm217bb_odBoxOk 4 ⟨43, 44, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_4 :
    lm217bb_odBoxOk 4 ⟨44, 45, 8, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_5 :
    lm217bb_odBoxOk 4 ⟨90, 91, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_6 :
    lm217bb_odBoxOk 4 ⟨91, 92, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_7 :
    lm217bb_odBoxOk 4 ⟨92, 93, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_8 :
    lm217bb_odBoxOk 4 ⟨93, 94, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_9 :
    lm217bb_odBoxOk 4 ⟨188, 189, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_10 :
    lm217bb_odBoxOk 4 ⟨189, 190, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_11 :
    lm217bb_odBoxOk 4 ⟨190, 191, 32, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_12 :
    lm217bb_odBoxOk 4 ⟨191, 192, 32, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_13 :
    lm217bb_odBoxOk 4 ⟨384, 385, 64, 34, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_14 :
    lm217bb_odBoxOk 4 ⟨385, 387, 64, 34, 15, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_15 :
    lm217bb_odBoxOk 4 ⟨387, 389, 64, 34, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_16 :
    lm217bb_odBoxOk 4 ⟨389, 391, 64, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_17 :
    lm217bb_odBoxOk 4 ⟨391, 395, 64, 34, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_18 :
    lm217bb_odBoxOk 4 ⟨395, 399, 64, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_19 :
    lm217bb_odBoxOk 4 ⟨399, 403, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_20 :
    lm217bb_odBoxOk 4 ⟨403, 411, 64, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_21 :
    lm217bb_odBoxOk 4 ⟨411, 419, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_22 :
    lm217bb_odBoxOk 4 ⟨419, 427, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_23 :
    lm217bb_odBoxOk 4 ⟨427, 435, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_24 :
    lm217bb_odBoxOk 4 ⟨435, 451, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_25 :
    lm217bb_odBoxOk 4 ⟨451, 467, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_26 :
    lm217bb_odBoxOk 4 ⟨467, 483, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_27 :
    lm217bb_odBoxOk 4 ⟨483, 499, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_28 :
    lm217bb_odBoxOk 4 ⟨499, 515, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_29 :
    lm217bb_odBoxOk 4 ⟨515, 531, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_30 :
    lm217bb_odBoxOk 4 ⟨531, 563, 64, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_31 :
    lm217bb_odBoxOk 4 ⟨563, 595, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_32 :
    lm217bb_odBoxOk 4 ⟨595, 627, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_33 :
    lm217bb_odBoxOk 4 ⟨627, 659, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_34 :
    lm217bb_odBoxOk 4 ⟨659, 691, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_35 :
    lm217bb_odBoxOk 4 ⟨691, 723, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_36 :
    lm217bb_odBoxOk 4 ⟨723, 755, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_37 :
    lm217bb_odBoxOk 4 ⟨755, 787, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_38 :
    lm217bb_odBoxOk 4 ⟨787, 819, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_39 :
    lm217bb_odBoxOk 4 ⟨819, 883, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_40 :
    lm217bb_odBoxOk 4 ⟨883, 947, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_41 :
    lm217bb_odBoxOk 4 ⟨947, 1011, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_42 :
    lm217bb_odBoxOk 4 ⟨1011, 1075, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_43 :
    lm217bb_odBoxOk 4 ⟨1075, 1139, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_44 :
    lm217bb_odBoxOk 4 ⟨1139, 1203, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_45 :
    lm217bb_odBoxOk 4 ⟨1203, 1267, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_46 :
    lm217bb_odBoxOk 4 ⟨1267, 1331, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_47 :
    lm217bb_odBoxOk 4 ⟨1331, 1395, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_48 :
    lm217bb_odBoxOk 4 ⟨1395, 1459, 64, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_49 :
    lm217bb_odBoxOk 4 ⟨1459, 1587, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_50 :
    lm217bb_odBoxOk 4 ⟨1587, 1715, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_51 :
    lm217bb_odBoxOk 4 ⟨1715, 1843, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_52 :
    lm217bb_odBoxOk 4 ⟨1843, 1971, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_53 :
    lm217bb_odBoxOk 4 ⟨1971, 2099, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_54 :
    lm217bb_odBoxOk 4 ⟨2099, 2227, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_55 :
    lm217bb_odBoxOk 4 ⟨2227, 2355, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od4_56 :
    lm217bb_odBoxOk 4 ⟨2355, 2560, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm217bb_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217bb_pPos lm217bb_pNeg
      lm217bb_pPosCol lm217bb_pNegCol 4036 4048 9495 9520 8000 4
      40 1 5 1 lm217bb_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od4_56 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
