/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217bbCore

/-!
# Mixed Odd Continuum Chunk 3 for `[0.5045, 0.5060] x [1.186875, 1.1900]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `lm217bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm217bb_od3_0 :
    lm217bb_odBoxOk 3 ⟨256, 257, 64, 36, 14, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_1 :
    lm217bb_odBoxOk 3 ⟨257, 259, 64, 36, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_2 :
    lm217bb_odBoxOk 3 ⟨259, 261, 64, 36, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_3 :
    lm217bb_odBoxOk 3 ⟨261, 263, 64, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_4 :
    lm217bb_odBoxOk 3 ⟨263, 265, 64, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_5 :
    lm217bb_odBoxOk 3 ⟨265, 267, 64, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_6 :
    lm217bb_odBoxOk 3 ⟨267, 269, 64, 36, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_7 :
    lm217bb_odBoxOk 3 ⟨269, 271, 64, 36, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_8 :
    lm217bb_odBoxOk 3 ⟨271, 273, 64, 36, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_9 :
    lm217bb_odBoxOk 3 ⟨273, 275, 64, 36, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_10 :
    lm217bb_odBoxOk 3 ⟨275, 277, 64, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_11 :
    lm217bb_odBoxOk 3 ⟨277, 279, 64, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_12 :
    lm217bb_odBoxOk 3 ⟨279, 283, 64, 36, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_13 :
    lm217bb_odBoxOk 3 ⟨283, 287, 64, 36, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_14 :
    lm217bb_odBoxOk 3 ⟨287, 291, 64, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_15 :
    lm217bb_odBoxOk 3 ⟨291, 295, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_16 :
    lm217bb_odBoxOk 3 ⟨295, 299, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_17 :
    lm217bb_odBoxOk 3 ⟨299, 303, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_18 :
    lm217bb_odBoxOk 3 ⟨303, 307, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_19 :
    lm217bb_odBoxOk 3 ⟨307, 311, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_20 :
    lm217bb_odBoxOk 3 ⟨311, 319, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_21 :
    lm217bb_odBoxOk 3 ⟨319, 327, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_22 :
    lm217bb_odBoxOk 3 ⟨327, 335, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_23 :
    lm217bb_odBoxOk 3 ⟨335, 343, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_24 :
    lm217bb_odBoxOk 3 ⟨343, 351, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_25 :
    lm217bb_odBoxOk 3 ⟨351, 359, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_26 :
    lm217bb_odBoxOk 3 ⟨359, 375, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_27 :
    lm217bb_odBoxOk 3 ⟨375, 391, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_28 :
    lm217bb_odBoxOk 3 ⟨391, 407, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_29 :
    lm217bb_odBoxOk 3 ⟨407, 423, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_30 :
    lm217bb_odBoxOk 3 ⟨423, 439, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_31 :
    lm217bb_odBoxOk 3 ⟨439, 455, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_32 :
    lm217bb_odBoxOk 3 ⟨455, 471, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_33 :
    lm217bb_odBoxOk 3 ⟨471, 487, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_34 :
    lm217bb_odBoxOk 3 ⟨487, 503, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_35 :
    lm217bb_odBoxOk 3 ⟨503, 519, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_36 :
    lm217bb_odBoxOk 3 ⟨519, 535, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_37 :
    lm217bb_odBoxOk 3 ⟨535, 551, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_38 :
    lm217bb_odBoxOk 3 ⟨551, 567, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_39 :
    lm217bb_odBoxOk 3 ⟨567, 583, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_40 :
    lm217bb_odBoxOk 3 ⟨583, 599, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_41 :
    lm217bb_odBoxOk 3 ⟨599, 615, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_42 :
    lm217bb_odBoxOk 3 ⟨615, 647, 64, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_43 :
    lm217bb_odBoxOk 3 ⟨647, 679, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_44 :
    lm217bb_odBoxOk 3 ⟨679, 711, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_45 :
    lm217bb_odBoxOk 3 ⟨711, 743, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_46 :
    lm217bb_odBoxOk 3 ⟨743, 775, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_47 :
    lm217bb_odBoxOk 3 ⟨775, 807, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_48 :
    lm217bb_odBoxOk 3 ⟨807, 871, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_49 :
    lm217bb_odBoxOk 3 ⟨871, 935, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_50 :
    lm217bb_odBoxOk 3 ⟨935, 999, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_51 :
    lm217bb_odBoxOk 3 ⟨999, 1063, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_52 :
    lm217bb_odBoxOk 3 ⟨1063, 1127, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_53 :
    lm217bb_odBoxOk 3 ⟨1127, 1191, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_54 :
    lm217bb_odBoxOk 3 ⟨1191, 1319, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_55 :
    lm217bb_odBoxOk 3 ⟨1319, 1447, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_56 :
    lm217bb_odBoxOk 3 ⟨1447, 1575, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_57 :
    lm217bb_odBoxOk 3 ⟨1575, 1703, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_58 :
    lm217bb_odBoxOk 3 ⟨1703, 1831, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_59 :
    lm217bb_odBoxOk 3 ⟨1831, 1959, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_60 :
    lm217bb_odBoxOk 3 ⟨1959, 2087, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_61 :
    lm217bb_odBoxOk 3 ⟨2087, 2343, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od3_62 :
    lm217bb_odBoxOk 3 ⟨2343, 2560, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm217bb_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217bb_pPos lm217bb_pNeg
      lm217bb_pPosCol lm217bb_pNegCol 4036 4048 9495 9520 8000 3
      40 1 4 1 lm217bb_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od3_62 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
