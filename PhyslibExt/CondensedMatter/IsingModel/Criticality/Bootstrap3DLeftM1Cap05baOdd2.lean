/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap05baCore

/-!
# Mixed Odd Continuum Chunk 2 for `[0.501875, 0.5030] x [1.14475, 1.147375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `lm1Cap05ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Cap05ba_od2_0 :
    lm1Cap05ba_odBoxOk 2 ⟨48, 49, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_1 :
    lm1Cap05ba_odBoxOk 2 ⟨49, 50, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_2 :
    lm1Cap05ba_odBoxOk 2 ⟨50, 51, 16, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_3 :
    lm1Cap05ba_odBoxOk 2 ⟨102, 103, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_4 :
    lm1Cap05ba_odBoxOk 2 ⟨103, 104, 32, 37, 13, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_5 :
    lm1Cap05ba_odBoxOk 2 ⟨208, 209, 64, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_6 :
    lm1Cap05ba_odBoxOk 2 ⟨209, 211, 64, 37, 14, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_7 :
    lm1Cap05ba_odBoxOk 2 ⟨211, 213, 64, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_8 :
    lm1Cap05ba_odBoxOk 2 ⟨213, 217, 64, 37, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_9 :
    lm1Cap05ba_odBoxOk 2 ⟨217, 221, 64, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_10 :
    lm1Cap05ba_odBoxOk 2 ⟨221, 225, 64, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_11 :
    lm1Cap05ba_odBoxOk 2 ⟨225, 229, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_12 :
    lm1Cap05ba_odBoxOk 2 ⟨229, 233, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_13 :
    lm1Cap05ba_odBoxOk 2 ⟨233, 237, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_14 :
    lm1Cap05ba_odBoxOk 2 ⟨237, 241, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_15 :
    lm1Cap05ba_odBoxOk 2 ⟨241, 249, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_16 :
    lm1Cap05ba_odBoxOk 2 ⟨249, 257, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_17 :
    lm1Cap05ba_odBoxOk 2 ⟨257, 265, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_18 :
    lm1Cap05ba_odBoxOk 2 ⟨265, 273, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_19 :
    lm1Cap05ba_odBoxOk 2 ⟨273, 281, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_20 :
    lm1Cap05ba_odBoxOk 2 ⟨281, 289, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_21 :
    lm1Cap05ba_odBoxOk 2 ⟨289, 297, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_22 :
    lm1Cap05ba_odBoxOk 2 ⟨297, 301, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_23 :
    lm1Cap05ba_odBoxOk 2 ⟨301, 305, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_24 :
    lm1Cap05ba_odBoxOk 2 ⟨305, 309, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_25 :
    lm1Cap05ba_odBoxOk 2 ⟨309, 313, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_26 :
    lm1Cap05ba_odBoxOk 2 ⟨313, 317, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_27 :
    lm1Cap05ba_odBoxOk 2 ⟨317, 321, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_28 :
    lm1Cap05ba_odBoxOk 2 ⟨321, 325, 64, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_29 :
    lm1Cap05ba_odBoxOk 2 ⟨325, 329, 64, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_30 :
    lm1Cap05ba_odBoxOk 2 ⟨329, 333, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_31 :
    lm1Cap05ba_odBoxOk 2 ⟨333, 337, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_32 :
    lm1Cap05ba_odBoxOk 2 ⟨337, 341, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_33 :
    lm1Cap05ba_odBoxOk 2 ⟨341, 349, 64, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_34 :
    lm1Cap05ba_odBoxOk 2 ⟨349, 357, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_35 :
    lm1Cap05ba_odBoxOk 2 ⟨357, 365, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_36 :
    lm1Cap05ba_odBoxOk 2 ⟨365, 373, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_37 :
    lm1Cap05ba_odBoxOk 2 ⟨373, 381, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_38 :
    lm1Cap05ba_odBoxOk 2 ⟨381, 397, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_39 :
    lm1Cap05ba_odBoxOk 2 ⟨397, 413, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_40 :
    lm1Cap05ba_odBoxOk 2 ⟨413, 429, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_41 :
    lm1Cap05ba_odBoxOk 2 ⟨429, 445, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_42 :
    lm1Cap05ba_odBoxOk 2 ⟨445, 461, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_43 :
    lm1Cap05ba_odBoxOk 2 ⟨461, 477, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_44 :
    lm1Cap05ba_odBoxOk 2 ⟨477, 509, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_45 :
    lm1Cap05ba_odBoxOk 2 ⟨509, 541, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_46 :
    lm1Cap05ba_odBoxOk 2 ⟨541, 573, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_47 :
    lm1Cap05ba_odBoxOk 2 ⟨573, 605, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_48 :
    lm1Cap05ba_odBoxOk 2 ⟨605, 637, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_49 :
    lm1Cap05ba_odBoxOk 2 ⟨637, 669, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_50 :
    lm1Cap05ba_odBoxOk 2 ⟨669, 701, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_51 :
    lm1Cap05ba_odBoxOk 2 ⟨701, 765, 64, 30, 9, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_52 :
    lm1Cap05ba_odBoxOk 2 ⟨765, 829, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_53 :
    lm1Cap05ba_odBoxOk 2 ⟨829, 893, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_54 :
    lm1Cap05ba_odBoxOk 2 ⟨893, 957, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_55 :
    lm1Cap05ba_odBoxOk 2 ⟨957, 1021, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_56 :
    lm1Cap05ba_odBoxOk 2 ⟨1021, 1085, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_57 :
    lm1Cap05ba_odBoxOk 2 ⟨1085, 1149, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_58 :
    lm1Cap05ba_odBoxOk 2 ⟨1149, 1213, 64, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_59 :
    lm1Cap05ba_odBoxOk 2 ⟨1213, 1277, 64, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_60 :
    lm1Cap05ba_odBoxOk 2 ⟨1277, 1405, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_61 :
    lm1Cap05ba_odBoxOk 2 ⟨1405, 1533, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_62 :
    lm1Cap05ba_odBoxOk 2 ⟨1533, 1661, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_63 :
    lm1Cap05ba_odBoxOk 2 ⟨1661, 1789, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_64 :
    lm1Cap05ba_odBoxOk 2 ⟨1789, 1917, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_65 :
    lm1Cap05ba_odBoxOk 2 ⟨1917, 2045, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_66 :
    lm1Cap05ba_odBoxOk 2 ⟨2045, 2173, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_67 :
    lm1Cap05ba_odBoxOk 2 ⟨2173, 2301, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_68 :
    lm1Cap05ba_odBoxOk 2 ⟨2301, 2429, 64, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od2_69 :
    lm1Cap05ba_odBoxOk 2 ⟨2429, 2560, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05ba_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05ba_pPos lm1Cap05ba_pNeg
      lm1Cap05ba_pPosCol lm1Cap05ba_pNegCol 4015 4024 9158 9179 8000 2
      40 1 3 1 lm1Cap05ba_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od2_69 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
