/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06bbabCore

/-!
# Mixed Odd Chunk 11 for `[0.516875,0.517]x[1.377,1.37725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..16]` for `m9sc_06bbab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_06bbab_od12_0 :
    m9sc_06bbab_odBoxOk 12
      ⟨52, 53, 4, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_1 :
    m9sc_06bbab_odBoxOk 12
      ⟨53, 54, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_2 :
    m9sc_06bbab_odBoxOk 12
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_3 :
    m9sc_06bbab_odBoxOk 12
      ⟨109, 111, 8, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_4 :
    m9sc_06bbab_odBoxOk 12
      ⟨111, 113, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_5 :
    m9sc_06bbab_odBoxOk 12
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_6 :
    m9sc_06bbab_odBoxOk 12
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_7 :
    m9sc_06bbab_odBoxOk 12
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_8 :
    m9sc_06bbab_odBoxOk 12
      ⟨119, 121, 8, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_9 :
    m9sc_06bbab_odBoxOk 12
      ⟨121, 123, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_10 :
    m9sc_06bbab_odBoxOk 12
      ⟨123, 125, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_11 :
    m9sc_06bbab_odBoxOk 12
      ⟨125, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_12 :
    m9sc_06bbab_odBoxOk 12
      ⟨127, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_13 :
    m9sc_06bbab_odBoxOk 12
      ⟨129, 131, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_14 :
    m9sc_06bbab_odBoxOk 12
      ⟨131, 135, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_15 :
    m9sc_06bbab_odBoxOk 12
      ⟨135, 139, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_16 :
    m9sc_06bbab_odBoxOk 12
      ⟨139, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_17 :
    m9sc_06bbab_odBoxOk 12
      ⟨143, 147, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_18 :
    m9sc_06bbab_odBoxOk 12
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_19 :
    m9sc_06bbab_odBoxOk 12
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_20 :
    m9sc_06bbab_odBoxOk 12
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_21 :
    m9sc_06bbab_odBoxOk 12
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_22 :
    m9sc_06bbab_odBoxOk 12
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_23 :
    m9sc_06bbab_odBoxOk 12
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_24 :
    m9sc_06bbab_odBoxOk 12
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_25 :
    m9sc_06bbab_odBoxOk 12
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_26 :
    m9sc_06bbab_odBoxOk 12
      ⟨179, 187, 8, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_27 :
    m9sc_06bbab_odBoxOk 12
      ⟨187, 195, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_28 :
    m9sc_06bbab_odBoxOk 12
      ⟨195, 203, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_29 :
    m9sc_06bbab_odBoxOk 12
      ⟨203, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_30 :
    m9sc_06bbab_odBoxOk 12
      ⟨211, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_31 :
    m9sc_06bbab_odBoxOk 12
      ⟨219, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_32 :
    m9sc_06bbab_odBoxOk 12
      ⟨227, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_33 :
    m9sc_06bbab_odBoxOk 12
      ⟨235, 243, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_34 :
    m9sc_06bbab_odBoxOk 12
      ⟨243, 251, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_35 :
    m9sc_06bbab_odBoxOk 12
      ⟨251, 259, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_36 :
    m9sc_06bbab_odBoxOk 12
      ⟨259, 267, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_37 :
    m9sc_06bbab_odBoxOk 12
      ⟨267, 275, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_38 :
    m9sc_06bbab_odBoxOk 12
      ⟨275, 283, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_39 :
    m9sc_06bbab_odBoxOk 12
      ⟨283, 291, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_40 :
    m9sc_06bbab_odBoxOk 12
      ⟨291, 307, 8, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_41 :
    m9sc_06bbab_odBoxOk 12
      ⟨307, 323, 8, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_42 :
    m9sc_06bbab_odBoxOk 12
      ⟨323, 339, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_43 :
    m9sc_06bbab_odBoxOk 12
      ⟨339, 355, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_44 :
    m9sc_06bbab_odBoxOk 12
      ⟨710, 739, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od12_45 :
    m9sc_06bbab_odBoxOk 12
      ⟨739, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9sc_06bbab_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 12
      48 1 13 1 m9sc_06bbab_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od12_45 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9sc_06bbab_od13_0 :
    m9sc_06bbab_odBoxOk 13
      ⟨56, 57, 4, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_1 :
    m9sc_06bbab_odBoxOk 13
      ⟨114, 115, 8, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_2 :
    m9sc_06bbab_odBoxOk 13
      ⟨115, 116, 8, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_3 :
    m9sc_06bbab_odBoxOk 13
      ⟨116, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_4 :
    m9sc_06bbab_odBoxOk 13
      ⟨117, 118, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_5 :
    m9sc_06bbab_odBoxOk 13
      ⟨59, 60, 4, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_6 :
    m9sc_06bbab_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_7 :
    m9sc_06bbab_odBoxOk 13
      ⟨61, 62, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_8 :
    m9sc_06bbab_odBoxOk 13
      ⟨62, 63, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_9 :
    m9sc_06bbab_odBoxOk 13
      ⟨63, 64, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_10 :
    m9sc_06bbab_odBoxOk 13
      ⟨64, 65, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_11 :
    m9sc_06bbab_odBoxOk 13
      ⟨65, 66, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_12 :
    m9sc_06bbab_odBoxOk 13
      ⟨66, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_13 :
    m9sc_06bbab_odBoxOk 13
      ⟨67, 68, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_14 :
    m9sc_06bbab_odBoxOk 13
      ⟨68, 69, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_15 :
    m9sc_06bbab_odBoxOk 13
      ⟨69, 71, 4, 31, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_16 :
    m9sc_06bbab_odBoxOk 13
      ⟨71, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_17 :
    m9sc_06bbab_odBoxOk 13
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_18 :
    m9sc_06bbab_odBoxOk 13
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_19 :
    m9sc_06bbab_odBoxOk 13
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_20 :
    m9sc_06bbab_odBoxOk 13
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_21 :
    m9sc_06bbab_odBoxOk 13
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_22 :
    m9sc_06bbab_odBoxOk 13
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_23 :
    m9sc_06bbab_odBoxOk 13
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_24 :
    m9sc_06bbab_odBoxOk 13
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_25 :
    m9sc_06bbab_odBoxOk 13
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_26 :
    m9sc_06bbab_odBoxOk 13
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_27 :
    m9sc_06bbab_odBoxOk 13
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_28 :
    m9sc_06bbab_odBoxOk 13
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_29 :
    m9sc_06bbab_odBoxOk 13
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_30 :
    m9sc_06bbab_odBoxOk 13
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_31 :
    m9sc_06bbab_odBoxOk 13
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_32 :
    m9sc_06bbab_odBoxOk 13
      ⟨103, 105, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_33 :
    m9sc_06bbab_odBoxOk 13
      ⟨105, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_34 :
    m9sc_06bbab_odBoxOk 13
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_35 :
    m9sc_06bbab_odBoxOk 13
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_36 :
    m9sc_06bbab_odBoxOk 13
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_37 :
    m9sc_06bbab_odBoxOk 13
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_38 :
    m9sc_06bbab_odBoxOk 13
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_39 :
    m9sc_06bbab_odBoxOk 13
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_40 :
    m9sc_06bbab_odBoxOk 13
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_41 :
    m9sc_06bbab_odBoxOk 13
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_42 :
    m9sc_06bbab_odBoxOk 13
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_43 :
    m9sc_06bbab_odBoxOk 13
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_44 :
    m9sc_06bbab_odBoxOk 13
      ⟨149, 153, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_45 :
    m9sc_06bbab_odBoxOk 13
      ⟨153, 157, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_46 :
    m9sc_06bbab_odBoxOk 13
      ⟨157, 165, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_47 :
    m9sc_06bbab_odBoxOk 13
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_48 :
    m9sc_06bbab_odBoxOk 13
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_49 :
    m9sc_06bbab_odBoxOk 13
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od13_50 :
    m9sc_06bbab_odBoxOk 13
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9sc_06bbab_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 13
      48 1 14 1 m9sc_06bbab_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od13_50 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9sc_06bbab_od14_0 :
    m9sc_06bbab_odBoxOk 14
      ⟨60, 61, 4, 33, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_1 :
    m9sc_06bbab_odBoxOk 14
      ⟨61, 62, 4, 33, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_2 :
    m9sc_06bbab_odBoxOk 14
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_3 :
    m9sc_06bbab_odBoxOk 14
      ⟨63, 64, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_4 :
    m9sc_06bbab_odBoxOk 14
      ⟨64, 65, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_5 :
    m9sc_06bbab_odBoxOk 14
      ⟨65, 66, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_6 :
    m9sc_06bbab_odBoxOk 14
      ⟨66, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_7 :
    m9sc_06bbab_odBoxOk 14
      ⟨67, 68, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_8 :
    m9sc_06bbab_odBoxOk 14
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_9 :
    m9sc_06bbab_odBoxOk 14
      ⟨69, 71, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_10 :
    m9sc_06bbab_odBoxOk 14
      ⟨71, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_11 :
    m9sc_06bbab_odBoxOk 14
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_12 :
    m9sc_06bbab_odBoxOk 14
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_13 :
    m9sc_06bbab_odBoxOk 14
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_14 :
    m9sc_06bbab_odBoxOk 14
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_15 :
    m9sc_06bbab_odBoxOk 14
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_16 :
    m9sc_06bbab_odBoxOk 14
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_17 :
    m9sc_06bbab_odBoxOk 14
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_18 :
    m9sc_06bbab_odBoxOk 14
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_19 :
    m9sc_06bbab_odBoxOk 14
      ⟨89, 93, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_20 :
    m9sc_06bbab_odBoxOk 14
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_21 :
    m9sc_06bbab_odBoxOk 14
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_22 :
    m9sc_06bbab_odBoxOk 14
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_23 :
    m9sc_06bbab_odBoxOk 14
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_24 :
    m9sc_06bbab_odBoxOk 14
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_25 :
    m9sc_06bbab_odBoxOk 14
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_26 :
    m9sc_06bbab_odBoxOk 14
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_27 :
    m9sc_06bbab_odBoxOk 14
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_28 :
    m9sc_06bbab_odBoxOk 14
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_29 :
    m9sc_06bbab_odBoxOk 14
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_30 :
    m9sc_06bbab_odBoxOk 14
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_31 :
    m9sc_06bbab_odBoxOk 14
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_32 :
    m9sc_06bbab_odBoxOk 14
      ⟨141, 149, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_33 :
    m9sc_06bbab_odBoxOk 14
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_34 :
    m9sc_06bbab_odBoxOk 14
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_35 :
    m9sc_06bbab_odBoxOk 14
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_36 :
    m9sc_06bbab_odBoxOk 14
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_37 :
    m9sc_06bbab_odBoxOk 14
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od14_38 :
    m9sc_06bbab_odBoxOk 14
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9sc_06bbab_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 14
      48 1 15 1 m9sc_06bbab_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od14_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9sc_06bbab_od15_0 :
    m9sc_06bbab_odBoxOk 15
      ⟨64, 65, 4, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_1 :
    m9sc_06bbab_odBoxOk 15
      ⟨65, 66, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_2 :
    m9sc_06bbab_odBoxOk 15
      ⟨66, 67, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_3 :
    m9sc_06bbab_odBoxOk 15
      ⟨67, 68, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_4 :
    m9sc_06bbab_odBoxOk 15
      ⟨68, 69, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_5 :
    m9sc_06bbab_odBoxOk 15
      ⟨69, 70, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_6 :
    m9sc_06bbab_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_7 :
    m9sc_06bbab_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_8 :
    m9sc_06bbab_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_9 :
    m9sc_06bbab_odBoxOk 15
      ⟨73, 74, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_10 :
    m9sc_06bbab_odBoxOk 15
      ⟨74, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_11 :
    m9sc_06bbab_odBoxOk 15
      ⟨75, 77, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_12 :
    m9sc_06bbab_odBoxOk 15
      ⟨77, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_13 :
    m9sc_06bbab_odBoxOk 15
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_14 :
    m9sc_06bbab_odBoxOk 15
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_15 :
    m9sc_06bbab_odBoxOk 15
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_16 :
    m9sc_06bbab_odBoxOk 15
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_17 :
    m9sc_06bbab_odBoxOk 15
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_18 :
    m9sc_06bbab_odBoxOk 15
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_19 :
    m9sc_06bbab_odBoxOk 15
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_20 :
    m9sc_06bbab_odBoxOk 15
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_21 :
    m9sc_06bbab_odBoxOk 15
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_22 :
    m9sc_06bbab_odBoxOk 15
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_23 :
    m9sc_06bbab_odBoxOk 15
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_24 :
    m9sc_06bbab_odBoxOk 15
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_25 :
    m9sc_06bbab_odBoxOk 15
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_26 :
    m9sc_06bbab_odBoxOk 15
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_27 :
    m9sc_06bbab_odBoxOk 15
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_28 :
    m9sc_06bbab_odBoxOk 15
      ⟨109, 113, 4, 21, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_29 :
    m9sc_06bbab_odBoxOk 15
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_30 :
    m9sc_06bbab_odBoxOk 15
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_31 :
    m9sc_06bbab_odBoxOk 15
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_32 :
    m9sc_06bbab_odBoxOk 15
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_33 :
    m9sc_06bbab_odBoxOk 15
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_34 :
    m9sc_06bbab_odBoxOk 15
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_35 :
    m9sc_06bbab_odBoxOk 15
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_36 :
    m9sc_06bbab_odBoxOk 15
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_37 :
    m9sc_06bbab_odBoxOk 15
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_38 :
    m9sc_06bbab_odBoxOk 15
      ⟨149, 153, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_39 :
    m9sc_06bbab_odBoxOk 15
      ⟨153, 157, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_40 :
    m9sc_06bbab_odBoxOk 15
      ⟨157, 161, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_41 :
    m9sc_06bbab_odBoxOk 15
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_42 :
    m9sc_06bbab_odBoxOk 15
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_43 :
    m9sc_06bbab_odBoxOk 15
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_44 :
    m9sc_06bbab_odBoxOk 15
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od15_45 :
    m9sc_06bbab_odBoxOk 15
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9sc_06bbab_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 15
      48 1 16 1 m9sc_06bbab_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od15_45 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9sc_06bbab_od16_0 :
    m9sc_06bbab_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_1 :
    m9sc_06bbab_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_2 :
    m9sc_06bbab_odBoxOk 16
      ⟨70, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_3 :
    m9sc_06bbab_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_4 :
    m9sc_06bbab_odBoxOk 16
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_5 :
    m9sc_06bbab_odBoxOk 16
      ⟨73, 74, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_6 :
    m9sc_06bbab_odBoxOk 16
      ⟨37, 38, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_7 :
    m9sc_06bbab_odBoxOk 16
      ⟨38, 39, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_8 :
    m9sc_06bbab_odBoxOk 16
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_9 :
    m9sc_06bbab_odBoxOk 16
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_10 :
    m9sc_06bbab_odBoxOk 16
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_11 :
    m9sc_06bbab_odBoxOk 16
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_12 :
    m9sc_06bbab_odBoxOk 16
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_13 :
    m9sc_06bbab_odBoxOk 16
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_14 :
    m9sc_06bbab_odBoxOk 16
      ⟨45, 47, 2, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_15 :
    m9sc_06bbab_odBoxOk 16
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_16 :
    m9sc_06bbab_odBoxOk 16
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_17 :
    m9sc_06bbab_odBoxOk 16
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_18 :
    m9sc_06bbab_odBoxOk 16
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_19 :
    m9sc_06bbab_odBoxOk 16
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_20 :
    m9sc_06bbab_odBoxOk 16
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_21 :
    m9sc_06bbab_odBoxOk 16
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_22 :
    m9sc_06bbab_odBoxOk 16
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_23 :
    m9sc_06bbab_odBoxOk 16
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_24 :
    m9sc_06bbab_odBoxOk 16
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_25 :
    m9sc_06bbab_odBoxOk 16
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_26 :
    m9sc_06bbab_odBoxOk 16
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_27 :
    m9sc_06bbab_odBoxOk 16
      ⟨71, 75, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_28 :
    m9sc_06bbab_odBoxOk 16
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_29 :
    m9sc_06bbab_odBoxOk 16
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_30 :
    m9sc_06bbab_odBoxOk 16
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_31 :
    m9sc_06bbab_odBoxOk 16
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od16_32 :
    m9sc_06bbab_odBoxOk 16
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9sc_06bbab_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 16
      48 1 17 1 m9sc_06bbab_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od16_32 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
