/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3aCore

/-!
# Mixed Odd Continuum Chunk 2 for `[0.501828125, 0.501875] x [1.1355, 1.1450]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `lm1CapSl3a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl3a_od2_0 :
    lm1CapSl3a_odBoxOk 2 ⟨48, 49, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_1 :
    lm1CapSl3a_odBoxOk 2 ⟨49, 50, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_2 :
    lm1CapSl3a_odBoxOk 2 ⟨50, 51, 16, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_3 :
    lm1CapSl3a_odBoxOk 2 ⟨102, 103, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_4 :
    lm1CapSl3a_odBoxOk 2 ⟨103, 104, 32, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_5 :
    lm1CapSl3a_odBoxOk 2 ⟨104, 105, 32, 37, 15, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_6 :
    lm1CapSl3a_odBoxOk 2 ⟨105, 106, 32, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_7 :
    lm1CapSl3a_odBoxOk 2 ⟨106, 107, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_8 :
    lm1CapSl3a_odBoxOk 2 ⟨107, 109, 32, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_9 :
    lm1CapSl3a_odBoxOk 2 ⟨109, 111, 32, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_10 :
    lm1CapSl3a_odBoxOk 2 ⟨111, 113, 32, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_11 :
    lm1CapSl3a_odBoxOk 2 ⟨113, 115, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_12 :
    lm1CapSl3a_odBoxOk 2 ⟨115, 117, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_13 :
    lm1CapSl3a_odBoxOk 2 ⟨117, 119, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_14 :
    lm1CapSl3a_odBoxOk 2 ⟨119, 121, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_15 :
    lm1CapSl3a_odBoxOk 2 ⟨121, 125, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_16 :
    lm1CapSl3a_odBoxOk 2 ⟨125, 129, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_17 :
    lm1CapSl3a_odBoxOk 2 ⟨129, 133, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_18 :
    lm1CapSl3a_odBoxOk 2 ⟨133, 137, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_19 :
    lm1CapSl3a_odBoxOk 2 ⟨137, 141, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_20 :
    lm1CapSl3a_odBoxOk 2 ⟨141, 145, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_21 :
    lm1CapSl3a_odBoxOk 2 ⟨145, 149, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_22 :
    lm1CapSl3a_odBoxOk 2 ⟨149, 151, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_23 :
    lm1CapSl3a_odBoxOk 2 ⟨151, 153, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_24 :
    lm1CapSl3a_odBoxOk 2 ⟨153, 155, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_25 :
    lm1CapSl3a_odBoxOk 2 ⟨155, 157, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_26 :
    lm1CapSl3a_odBoxOk 2 ⟨157, 159, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_27 :
    lm1CapSl3a_odBoxOk 2 ⟨159, 161, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_28 :
    lm1CapSl3a_odBoxOk 2 ⟨161, 163, 32, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_29 :
    lm1CapSl3a_odBoxOk 2 ⟨163, 165, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_30 :
    lm1CapSl3a_odBoxOk 2 ⟨165, 167, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_31 :
    lm1CapSl3a_odBoxOk 2 ⟨167, 169, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_32 :
    lm1CapSl3a_odBoxOk 2 ⟨169, 171, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_33 :
    lm1CapSl3a_odBoxOk 2 ⟨171, 175, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_34 :
    lm1CapSl3a_odBoxOk 2 ⟨175, 179, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_35 :
    lm1CapSl3a_odBoxOk 2 ⟨179, 183, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_36 :
    lm1CapSl3a_odBoxOk 2 ⟨183, 187, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_37 :
    lm1CapSl3a_odBoxOk 2 ⟨187, 195, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_38 :
    lm1CapSl3a_odBoxOk 2 ⟨195, 203, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_39 :
    lm1CapSl3a_odBoxOk 2 ⟨203, 211, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_40 :
    lm1CapSl3a_odBoxOk 2 ⟨211, 219, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_41 :
    lm1CapSl3a_odBoxOk 2 ⟨219, 227, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_42 :
    lm1CapSl3a_odBoxOk 2 ⟨227, 235, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_43 :
    lm1CapSl3a_odBoxOk 2 ⟨235, 251, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_44 :
    lm1CapSl3a_odBoxOk 2 ⟨251, 267, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_45 :
    lm1CapSl3a_odBoxOk 2 ⟨267, 283, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_46 :
    lm1CapSl3a_odBoxOk 2 ⟨283, 299, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_47 :
    lm1CapSl3a_odBoxOk 2 ⟨299, 315, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_48 :
    lm1CapSl3a_odBoxOk 2 ⟨315, 331, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_49 :
    lm1CapSl3a_odBoxOk 2 ⟨331, 347, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_50 :
    lm1CapSl3a_odBoxOk 2 ⟨347, 363, 32, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_51 :
    lm1CapSl3a_odBoxOk 2 ⟨363, 395, 32, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_52 :
    lm1CapSl3a_odBoxOk 2 ⟨395, 427, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_53 :
    lm1CapSl3a_odBoxOk 2 ⟨427, 459, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_54 :
    lm1CapSl3a_odBoxOk 2 ⟨459, 491, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_55 :
    lm1CapSl3a_odBoxOk 2 ⟨491, 523, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_56 :
    lm1CapSl3a_odBoxOk 2 ⟨523, 555, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_57 :
    lm1CapSl3a_odBoxOk 2 ⟨555, 587, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_58 :
    lm1CapSl3a_odBoxOk 2 ⟨587, 619, 32, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_59 :
    lm1CapSl3a_odBoxOk 2 ⟨619, 651, 32, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_60 :
    lm1CapSl3a_odBoxOk 2 ⟨651, 715, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_61 :
    lm1CapSl3a_odBoxOk 2 ⟨715, 779, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_62 :
    lm1CapSl3a_odBoxOk 2 ⟨779, 843, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_63 :
    lm1CapSl3a_odBoxOk 2 ⟨843, 907, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_64 :
    lm1CapSl3a_odBoxOk 2 ⟨907, 971, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_65 :
    lm1CapSl3a_odBoxOk 2 ⟨971, 1035, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_66 :
    lm1CapSl3a_odBoxOk 2 ⟨1035, 1099, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_67 :
    lm1CapSl3a_odBoxOk 2 ⟨1099, 1163, 32, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od2_68 :
    lm1CapSl3a_odBoxOk 2 ⟨1163, 1280, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1CapSl3a_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3a_pPos lm1CapSl3a_pNeg
      lm1CapSl3a_pPosCol lm1CapSl3a_pNegCol 32117 32120 72672 73280 64000 2
      40 1 3 1 lm1CapSl3a_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od2_68 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
