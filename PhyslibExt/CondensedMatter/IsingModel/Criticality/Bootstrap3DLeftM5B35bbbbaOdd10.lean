/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaCore

/-!
# Mixed Odd Chunk 10 for `[0.511625,0.512]x[1.32875,1.329375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..12]` for `m5b_35bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_35bbbba_od10_0 :
    m5b_35bbbba_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_1 :
    m5b_35bbbba_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_2 :
    m5b_35bbbba_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_3 :
    m5b_35bbbba_odBoxOk 10
      ⟨91, 92, 8, 37, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_4 :
    m5b_35bbbba_odBoxOk 10
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_5 :
    m5b_35bbbba_odBoxOk 10
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_6 :
    m5b_35bbbba_odBoxOk 10
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_7 :
    m5b_35bbbba_odBoxOk 10
      ⟨95, 97, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_8 :
    m5b_35bbbba_odBoxOk 10
      ⟨97, 99, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_9 :
    m5b_35bbbba_odBoxOk 10
      ⟨99, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_10 :
    m5b_35bbbba_odBoxOk 10
      ⟨101, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_11 :
    m5b_35bbbba_odBoxOk 10
      ⟨103, 105, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_12 :
    m5b_35bbbba_odBoxOk 10
      ⟨105, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_13 :
    m5b_35bbbba_odBoxOk 10
      ⟨107, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_14 :
    m5b_35bbbba_odBoxOk 10
      ⟨109, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_15 :
    m5b_35bbbba_odBoxOk 10
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_16 :
    m5b_35bbbba_odBoxOk 10
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_17 :
    m5b_35bbbba_odBoxOk 10
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_18 :
    m5b_35bbbba_odBoxOk 10
      ⟨117, 119, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_19 :
    m5b_35bbbba_odBoxOk 10
      ⟨119, 121, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_20 :
    m5b_35bbbba_odBoxOk 10
      ⟨121, 123, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_21 :
    m5b_35bbbba_odBoxOk 10
      ⟨123, 127, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_22 :
    m5b_35bbbba_odBoxOk 10
      ⟨127, 131, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_23 :
    m5b_35bbbba_odBoxOk 10
      ⟨131, 135, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_24 :
    m5b_35bbbba_odBoxOk 10
      ⟨135, 139, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_25 :
    m5b_35bbbba_odBoxOk 10
      ⟨139, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_26 :
    m5b_35bbbba_odBoxOk 10
      ⟨143, 147, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_27 :
    m5b_35bbbba_odBoxOk 10
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_28 :
    m5b_35bbbba_odBoxOk 10
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_29 :
    m5b_35bbbba_odBoxOk 10
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_30 :
    m5b_35bbbba_odBoxOk 10
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_31 :
    m5b_35bbbba_odBoxOk 10
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_32 :
    m5b_35bbbba_odBoxOk 10
      ⟨167, 175, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_33 :
    m5b_35bbbba_odBoxOk 10
      ⟨175, 183, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_34 :
    m5b_35bbbba_odBoxOk 10
      ⟨183, 191, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_35 :
    m5b_35bbbba_odBoxOk 10
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_36 :
    m5b_35bbbba_odBoxOk 10
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_37 :
    m5b_35bbbba_odBoxOk 10
      ⟨207, 215, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_38 :
    m5b_35bbbba_odBoxOk 10
      ⟨215, 223, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_39 :
    m5b_35bbbba_odBoxOk 10
      ⟨223, 231, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_40 :
    m5b_35bbbba_odBoxOk 10
      ⟨231, 239, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_41 :
    m5b_35bbbba_odBoxOk 10
      ⟨239, 255, 8, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_42 :
    m5b_35bbbba_odBoxOk 10
      ⟨255, 271, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_43 :
    m5b_35bbbba_odBoxOk 10
      ⟨271, 287, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_44 :
    m5b_35bbbba_odBoxOk 10
      ⟨287, 303, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_45 :
    m5b_35bbbba_odBoxOk 10
      ⟨303, 319, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_46 :
    m5b_35bbbba_odBoxOk 10
      ⟨319, 335, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_47 :
    m5b_35bbbba_odBoxOk 10
      ⟨335, 351, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_48 :
    m5b_35bbbba_odBoxOk 10
      ⟨351, 367, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od10_49 :
    m5b_35bbbba_odBoxOk 10
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_35bbbba_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 10
      48 1 11 1 m5b_35bbbba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od10_49 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od11_0 :
    m5b_35bbbba_odBoxOk 11
      ⟨48, 49, 4, 36, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_1 :
    m5b_35bbbba_odBoxOk 11
      ⟨98, 99, 8, 36, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_2 :
    m5b_35bbbba_odBoxOk 11
      ⟨99, 100, 8, 36, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_3 :
    m5b_35bbbba_odBoxOk 11
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_4 :
    m5b_35bbbba_odBoxOk 11
      ⟨101, 102, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_5 :
    m5b_35bbbba_odBoxOk 11
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_6 :
    m5b_35bbbba_odBoxOk 11
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_7 :
    m5b_35bbbba_odBoxOk 11
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_8 :
    m5b_35bbbba_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_9 :
    m5b_35bbbba_odBoxOk 11
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_10 :
    m5b_35bbbba_odBoxOk 11
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_11 :
    m5b_35bbbba_odBoxOk 11
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_12 :
    m5b_35bbbba_odBoxOk 11
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_13 :
    m5b_35bbbba_odBoxOk 11
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_14 :
    m5b_35bbbba_odBoxOk 11
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_15 :
    m5b_35bbbba_odBoxOk 11
      ⟨56, 57, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_16 :
    m5b_35bbbba_odBoxOk 11
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_17 :
    m5b_35bbbba_odBoxOk 11
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_18 :
    m5b_35bbbba_odBoxOk 11
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_19 :
    m5b_35bbbba_odBoxOk 11
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_20 :
    m5b_35bbbba_odBoxOk 11
      ⟨61, 62, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_21 :
    m5b_35bbbba_odBoxOk 11
      ⟨62, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_22 :
    m5b_35bbbba_odBoxOk 11
      ⟨63, 64, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_23 :
    m5b_35bbbba_odBoxOk 11
      ⟨32, 33, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_24 :
    m5b_35bbbba_odBoxOk 11
      ⟨33, 34, 2, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_25 :
    m5b_35bbbba_odBoxOk 11
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_26 :
    m5b_35bbbba_odBoxOk 11
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_27 :
    m5b_35bbbba_odBoxOk 11
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_28 :
    m5b_35bbbba_odBoxOk 11
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_29 :
    m5b_35bbbba_odBoxOk 11
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_30 :
    m5b_35bbbba_odBoxOk 11
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_31 :
    m5b_35bbbba_odBoxOk 11
      ⟨40, 41, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_32 :
    m5b_35bbbba_odBoxOk 11
      ⟨41, 43, 2, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_33 :
    m5b_35bbbba_odBoxOk 11
      ⟨43, 45, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_34 :
    m5b_35bbbba_odBoxOk 11
      ⟨45, 47, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_35 :
    m5b_35bbbba_odBoxOk 11
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_36 :
    m5b_35bbbba_odBoxOk 11
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_37 :
    m5b_35bbbba_odBoxOk 11
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_38 :
    m5b_35bbbba_odBoxOk 11
      ⟨53, 55, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_39 :
    m5b_35bbbba_odBoxOk 11
      ⟨55, 57, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_40 :
    m5b_35bbbba_odBoxOk 11
      ⟨57, 59, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_41 :
    m5b_35bbbba_odBoxOk 11
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_42 :
    m5b_35bbbba_odBoxOk 11
      ⟨61, 65, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_43 :
    m5b_35bbbba_odBoxOk 11
      ⟨65, 69, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_44 :
    m5b_35bbbba_odBoxOk 11
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_45 :
    m5b_35bbbba_odBoxOk 11
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_46 :
    m5b_35bbbba_odBoxOk 11
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_47 :
    m5b_35bbbba_odBoxOk 11
      ⟨81, 85, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_48 :
    m5b_35bbbba_odBoxOk 11
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_49 :
    m5b_35bbbba_odBoxOk 11
      ⟨178, 185, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od11_50 :
    m5b_35bbbba_odBoxOk 11
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5b_35bbbba_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 11
      48 1 12 1 m5b_35bbbba_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od11_50 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od12_0 :
    m5b_35bbbba_odBoxOk 12
      ⟨52, 53, 4, 35, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_1 :
    m5b_35bbbba_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_2 :
    m5b_35bbbba_odBoxOk 12
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_3 :
    m5b_35bbbba_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_4 :
    m5b_35bbbba_odBoxOk 12
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_5 :
    m5b_35bbbba_odBoxOk 12
      ⟨57, 58, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_6 :
    m5b_35bbbba_odBoxOk 12
      ⟨58, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_7 :
    m5b_35bbbba_odBoxOk 12
      ⟨59, 61, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_8 :
    m5b_35bbbba_odBoxOk 12
      ⟨61, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_9 :
    m5b_35bbbba_odBoxOk 12
      ⟨63, 65, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_10 :
    m5b_35bbbba_odBoxOk 12
      ⟨65, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_11 :
    m5b_35bbbba_odBoxOk 12
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_12 :
    m5b_35bbbba_odBoxOk 12
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_13 :
    m5b_35bbbba_odBoxOk 12
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_14 :
    m5b_35bbbba_odBoxOk 12
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_15 :
    m5b_35bbbba_odBoxOk 12
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_16 :
    m5b_35bbbba_odBoxOk 12
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_17 :
    m5b_35bbbba_odBoxOk 12
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_18 :
    m5b_35bbbba_odBoxOk 12
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_19 :
    m5b_35bbbba_odBoxOk 12
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_20 :
    m5b_35bbbba_odBoxOk 12
      ⟨85, 89, 4, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_21 :
    m5b_35bbbba_odBoxOk 12
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_22 :
    m5b_35bbbba_odBoxOk 12
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_23 :
    m5b_35bbbba_odBoxOk 12
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_24 :
    m5b_35bbbba_odBoxOk 12
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_25 :
    m5b_35bbbba_odBoxOk 12
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_26 :
    m5b_35bbbba_odBoxOk 12
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_27 :
    m5b_35bbbba_odBoxOk 12
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_28 :
    m5b_35bbbba_odBoxOk 12
      ⟨117, 121, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_29 :
    m5b_35bbbba_odBoxOk 12
      ⟨121, 129, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_30 :
    m5b_35bbbba_odBoxOk 12
      ⟨129, 137, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_31 :
    m5b_35bbbba_odBoxOk 12
      ⟨137, 145, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_32 :
    m5b_35bbbba_odBoxOk 12
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_33 :
    m5b_35bbbba_odBoxOk 12
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_34 :
    m5b_35bbbba_odBoxOk 12
      ⟨161, 169, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_35 :
    m5b_35bbbba_odBoxOk 12
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_36 :
    m5b_35bbbba_odBoxOk 12
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od12_37 :
    m5b_35bbbba_odBoxOk 12
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5b_35bbbba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 12
      48 1 13 1 m5b_35bbbba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od12_37 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
