/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbCore

/-!
# Mixed Odd Chunk 11 for `[0.51805,0.5184]x[1.320625,1.32125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..14]` for `b4_00ababb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00ababb_od12_0 :
    b4_00ababb_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_1 :
    b4_00ababb_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_2 :
    b4_00ababb_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_3 :
    b4_00ababb_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_4 :
    b4_00ababb_odBoxOk 12
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_5 :
    b4_00ababb_odBoxOk 12
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_6 :
    b4_00ababb_odBoxOk 12
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_7 :
    b4_00ababb_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_8 :
    b4_00ababb_odBoxOk 12
      ⟨112, 113, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_9 :
    b4_00ababb_odBoxOk 12
      ⟨113, 115, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_10 :
    b4_00ababb_odBoxOk 12
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_11 :
    b4_00ababb_odBoxOk 12
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_12 :
    b4_00ababb_odBoxOk 12
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_13 :
    b4_00ababb_odBoxOk 12
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_14 :
    b4_00ababb_odBoxOk 12
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_15 :
    b4_00ababb_odBoxOk 12
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_16 :
    b4_00ababb_odBoxOk 12
      ⟨127, 129, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_17 :
    b4_00ababb_odBoxOk 12
      ⟨129, 131, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_18 :
    b4_00ababb_odBoxOk 12
      ⟨131, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_19 :
    b4_00ababb_odBoxOk 12
      ⟨133, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_20 :
    b4_00ababb_odBoxOk 12
      ⟨135, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_21 :
    b4_00ababb_odBoxOk 12
      ⟨137, 139, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_22 :
    b4_00ababb_odBoxOk 12
      ⟨139, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_23 :
    b4_00ababb_odBoxOk 12
      ⟨141, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_24 :
    b4_00ababb_odBoxOk 12
      ⟨143, 147, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_25 :
    b4_00ababb_odBoxOk 12
      ⟨147, 151, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_26 :
    b4_00ababb_odBoxOk 12
      ⟨151, 155, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_27 :
    b4_00ababb_odBoxOk 12
      ⟨155, 159, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_28 :
    b4_00ababb_odBoxOk 12
      ⟨159, 163, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_29 :
    b4_00ababb_odBoxOk 12
      ⟨163, 167, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_30 :
    b4_00ababb_odBoxOk 12
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_31 :
    b4_00ababb_odBoxOk 12
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_32 :
    b4_00ababb_odBoxOk 12
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_33 :
    b4_00ababb_odBoxOk 12
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_34 :
    b4_00ababb_odBoxOk 12
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_35 :
    b4_00ababb_odBoxOk 12
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_36 :
    b4_00ababb_odBoxOk 12
      ⟨191, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_37 :
    b4_00ababb_odBoxOk 12
      ⟨195, 199, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_38 :
    b4_00ababb_odBoxOk 12
      ⟨199, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_39 :
    b4_00ababb_odBoxOk 12
      ⟨203, 207, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_40 :
    b4_00ababb_odBoxOk 12
      ⟨207, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_41 :
    b4_00ababb_odBoxOk 12
      ⟨211, 215, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_42 :
    b4_00ababb_odBoxOk 12
      ⟨215, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_43 :
    b4_00ababb_odBoxOk 12
      ⟨219, 223, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_44 :
    b4_00ababb_odBoxOk 12
      ⟨223, 231, 8, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_45 :
    b4_00ababb_odBoxOk 12
      ⟨231, 239, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_46 :
    b4_00ababb_odBoxOk 12
      ⟨239, 247, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_47 :
    b4_00ababb_odBoxOk 12
      ⟨247, 255, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_48 :
    b4_00ababb_odBoxOk 12
      ⟨255, 263, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_49 :
    b4_00ababb_odBoxOk 12
      ⟨263, 271, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_50 :
    b4_00ababb_odBoxOk 12
      ⟨271, 279, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_51 :
    b4_00ababb_odBoxOk 12
      ⟨279, 287, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_52 :
    b4_00ababb_odBoxOk 12
      ⟨287, 295, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_53 :
    b4_00ababb_odBoxOk 12
      ⟨295, 303, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_54 :
    b4_00ababb_odBoxOk 12
      ⟨303, 311, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_55 :
    b4_00ababb_odBoxOk 12
      ⟨311, 319, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_56 :
    b4_00ababb_odBoxOk 12
      ⟨319, 327, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_57 :
    b4_00ababb_odBoxOk 12
      ⟨327, 335, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_58 :
    b4_00ababb_odBoxOk 12
      ⟨335, 351, 8, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_59 :
    b4_00ababb_odBoxOk 12
      ⟨351, 367, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od12_60 :
    b4_00ababb_odBoxOk 12
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 12
      48 1 13 1 b4_00ababb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od12_60 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od13_0 :
    b4_00ababb_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_1 :
    b4_00ababb_odBoxOk 13
      ⟨57, 58, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_2 :
    b4_00ababb_odBoxOk 13
      ⟨58, 59, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_3 :
    b4_00ababb_odBoxOk 13
      ⟨59, 60, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_4 :
    b4_00ababb_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_5 :
    b4_00ababb_odBoxOk 13
      ⟨61, 62, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_6 :
    b4_00ababb_odBoxOk 13
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_7 :
    b4_00ababb_odBoxOk 13
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_8 :
    b4_00ababb_odBoxOk 13
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_9 :
    b4_00ababb_odBoxOk 13
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_10 :
    b4_00ababb_odBoxOk 13
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_11 :
    b4_00ababb_odBoxOk 13
      ⟨67, 68, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_12 :
    b4_00ababb_odBoxOk 13
      ⟨68, 69, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_13 :
    b4_00ababb_odBoxOk 13
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_14 :
    b4_00ababb_odBoxOk 13
      ⟨35, 36, 2, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_15 :
    b4_00ababb_odBoxOk 13
      ⟨36, 37, 2, 30, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_16 :
    b4_00ababb_odBoxOk 13
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_17 :
    b4_00ababb_odBoxOk 13
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_18 :
    b4_00ababb_odBoxOk 13
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_19 :
    b4_00ababb_odBoxOk 13
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_20 :
    b4_00ababb_odBoxOk 13
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_21 :
    b4_00ababb_odBoxOk 13
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_22 :
    b4_00ababb_odBoxOk 13
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_23 :
    b4_00ababb_odBoxOk 13
      ⟨22, 23, 1, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_24 :
    b4_00ababb_odBoxOk 13
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_25 :
    b4_00ababb_odBoxOk 13
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_26 :
    b4_00ababb_odBoxOk 13
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_27 :
    b4_00ababb_odBoxOk 13
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_28 :
    b4_00ababb_odBoxOk 13
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_29 :
    b4_00ababb_odBoxOk 13
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_30 :
    b4_00ababb_odBoxOk 13
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_31 :
    b4_00ababb_odBoxOk 13
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_32 :
    b4_00ababb_odBoxOk 13
      ⟨31, 33, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_33 :
    b4_00ababb_odBoxOk 13
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_34 :
    b4_00ababb_odBoxOk 13
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_35 :
    b4_00ababb_odBoxOk 13
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_36 :
    b4_00ababb_odBoxOk 13
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_37 :
    b4_00ababb_odBoxOk 13
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_38 :
    b4_00ababb_odBoxOk 13
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od13_39 :
    b4_00ababb_odBoxOk 13
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 13
      48 1 14 1 b4_00ababb_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od13_39 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od14_0 :
    b4_00ababb_odBoxOk 14
      ⟨60, 61, 4, 33, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_1 :
    b4_00ababb_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_2 :
    b4_00ababb_odBoxOk 14
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_3 :
    b4_00ababb_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_4 :
    b4_00ababb_odBoxOk 14
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_5 :
    b4_00ababb_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_6 :
    b4_00ababb_odBoxOk 14
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_7 :
    b4_00ababb_odBoxOk 14
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_8 :
    b4_00ababb_odBoxOk 14
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_9 :
    b4_00ababb_odBoxOk 14
      ⟨69, 70, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_10 :
    b4_00ababb_odBoxOk 14
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_11 :
    b4_00ababb_odBoxOk 14
      ⟨71, 72, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_12 :
    b4_00ababb_odBoxOk 14
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_13 :
    b4_00ababb_odBoxOk 14
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_14 :
    b4_00ababb_odBoxOk 14
      ⟨38, 39, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_15 :
    b4_00ababb_odBoxOk 14
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_16 :
    b4_00ababb_odBoxOk 14
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_17 :
    b4_00ababb_odBoxOk 14
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_18 :
    b4_00ababb_odBoxOk 14
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_19 :
    b4_00ababb_odBoxOk 14
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_20 :
    b4_00ababb_odBoxOk 14
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_21 :
    b4_00ababb_odBoxOk 14
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_22 :
    b4_00ababb_odBoxOk 14
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_23 :
    b4_00ababb_odBoxOk 14
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_24 :
    b4_00ababb_odBoxOk 14
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_25 :
    b4_00ababb_odBoxOk 14
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_26 :
    b4_00ababb_odBoxOk 14
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_27 :
    b4_00ababb_odBoxOk 14
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_28 :
    b4_00ababb_odBoxOk 14
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_29 :
    b4_00ababb_odBoxOk 14
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_30 :
    b4_00ababb_odBoxOk 14
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_31 :
    b4_00ababb_odBoxOk 14
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_32 :
    b4_00ababb_odBoxOk 14
      ⟨28, 29, 1, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_33 :
    b4_00ababb_odBoxOk 14
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_34 :
    b4_00ababb_odBoxOk 14
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_35 :
    b4_00ababb_odBoxOk 14
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_36 :
    b4_00ababb_odBoxOk 14
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_37 :
    b4_00ababb_odBoxOk 14
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_38 :
    b4_00ababb_odBoxOk 14
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_39 :
    b4_00ababb_odBoxOk 14
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_40 :
    b4_00ababb_odBoxOk 14
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_41 :
    b4_00ababb_odBoxOk 14
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_42 :
    b4_00ababb_odBoxOk 14
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_43 :
    b4_00ababb_odBoxOk 14
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_44 :
    b4_00ababb_odBoxOk 14
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_45 :
    b4_00ababb_odBoxOk 14
      ⟨41, 42, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_46 :
    b4_00ababb_odBoxOk 14
      ⟨42, 43, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_47 :
    b4_00ababb_odBoxOk 14
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_48 :
    b4_00ababb_odBoxOk 14
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od14_49 :
    b4_00ababb_odBoxOk 14
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 14
      48 1 15 1 b4_00ababb_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od14_49 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
