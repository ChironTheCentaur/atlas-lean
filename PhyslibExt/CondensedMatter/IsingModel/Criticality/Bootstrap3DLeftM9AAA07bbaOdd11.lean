/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA07bbaCore

/-!
# Mixed Odd Chunk 11 for `[0.5165,0.51675]x[1.365469,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..15]` for `m9aaa_07bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_07bba_od12_0 :
    m9aaa_07bba_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_1 :
    m9aaa_07bba_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_2 :
    m9aaa_07bba_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_3 :
    m9aaa_07bba_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_4 :
    m9aaa_07bba_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_5 :
    m9aaa_07bba_odBoxOk 12
      ⟨109, 110, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_6 :
    m9aaa_07bba_odBoxOk 12
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_7 :
    m9aaa_07bba_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_8 :
    m9aaa_07bba_odBoxOk 12
      ⟨112, 113, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_9 :
    m9aaa_07bba_odBoxOk 12
      ⟨113, 115, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_10 :
    m9aaa_07bba_odBoxOk 12
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_11 :
    m9aaa_07bba_odBoxOk 12
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_12 :
    m9aaa_07bba_odBoxOk 12
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_13 :
    m9aaa_07bba_odBoxOk 12
      ⟨121, 123, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_14 :
    m9aaa_07bba_odBoxOk 12
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_15 :
    m9aaa_07bba_odBoxOk 12
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_16 :
    m9aaa_07bba_odBoxOk 12
      ⟨127, 129, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_17 :
    m9aaa_07bba_odBoxOk 12
      ⟨129, 131, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_18 :
    m9aaa_07bba_odBoxOk 12
      ⟨131, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_19 :
    m9aaa_07bba_odBoxOk 12
      ⟨133, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_20 :
    m9aaa_07bba_odBoxOk 12
      ⟨135, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_21 :
    m9aaa_07bba_odBoxOk 12
      ⟨137, 141, 8, 31, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_22 :
    m9aaa_07bba_odBoxOk 12
      ⟨141, 145, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_23 :
    m9aaa_07bba_odBoxOk 12
      ⟨145, 149, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_24 :
    m9aaa_07bba_odBoxOk 12
      ⟨149, 153, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_25 :
    m9aaa_07bba_odBoxOk 12
      ⟨153, 157, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_26 :
    m9aaa_07bba_odBoxOk 12
      ⟨157, 161, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_27 :
    m9aaa_07bba_odBoxOk 12
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_28 :
    m9aaa_07bba_odBoxOk 12
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_29 :
    m9aaa_07bba_odBoxOk 12
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_30 :
    m9aaa_07bba_odBoxOk 12
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_31 :
    m9aaa_07bba_odBoxOk 12
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_32 :
    m9aaa_07bba_odBoxOk 12
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_33 :
    m9aaa_07bba_odBoxOk 12
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_34 :
    m9aaa_07bba_odBoxOk 12
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_35 :
    m9aaa_07bba_odBoxOk 12
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_36 :
    m9aaa_07bba_odBoxOk 12
      ⟨197, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_37 :
    m9aaa_07bba_odBoxOk 12
      ⟨201, 205, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_38 :
    m9aaa_07bba_odBoxOk 12
      ⟨205, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_39 :
    m9aaa_07bba_odBoxOk 12
      ⟨209, 213, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_40 :
    m9aaa_07bba_odBoxOk 12
      ⟨213, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_41 :
    m9aaa_07bba_odBoxOk 12
      ⟨217, 221, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_42 :
    m9aaa_07bba_odBoxOk 12
      ⟨221, 229, 8, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_43 :
    m9aaa_07bba_odBoxOk 12
      ⟨229, 237, 8, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_44 :
    m9aaa_07bba_odBoxOk 12
      ⟨237, 245, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_45 :
    m9aaa_07bba_odBoxOk 12
      ⟨245, 253, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_46 :
    m9aaa_07bba_odBoxOk 12
      ⟨253, 261, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_47 :
    m9aaa_07bba_odBoxOk 12
      ⟨261, 269, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_48 :
    m9aaa_07bba_odBoxOk 12
      ⟨269, 277, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_49 :
    m9aaa_07bba_odBoxOk 12
      ⟨277, 285, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_50 :
    m9aaa_07bba_odBoxOk 12
      ⟨285, 293, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_51 :
    m9aaa_07bba_odBoxOk 12
      ⟨293, 301, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_52 :
    m9aaa_07bba_odBoxOk 12
      ⟨301, 309, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_53 :
    m9aaa_07bba_odBoxOk 12
      ⟨309, 317, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_54 :
    m9aaa_07bba_odBoxOk 12
      ⟨317, 325, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_55 :
    m9aaa_07bba_odBoxOk 12
      ⟨325, 333, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_56 :
    m9aaa_07bba_odBoxOk 12
      ⟨333, 341, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_57 :
    m9aaa_07bba_odBoxOk 12
      ⟨341, 349, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_58 :
    m9aaa_07bba_odBoxOk 12
      ⟨349, 365, 8, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_59 :
    m9aaa_07bba_odBoxOk 12
      ⟨730, 749, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od12_60 :
    m9aaa_07bba_odBoxOk 12
      ⟨749, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9aaa_07bba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 12
      48 1 13 1 m9aaa_07bba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od12_60 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9aaa_07bba_od13_0 :
    m9aaa_07bba_odBoxOk 13
      ⟨56, 57, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_1 :
    m9aaa_07bba_odBoxOk 13
      ⟨57, 58, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_2 :
    m9aaa_07bba_odBoxOk 13
      ⟨58, 59, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_3 :
    m9aaa_07bba_odBoxOk 13
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_4 :
    m9aaa_07bba_odBoxOk 13
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_5 :
    m9aaa_07bba_odBoxOk 13
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_6 :
    m9aaa_07bba_odBoxOk 13
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_7 :
    m9aaa_07bba_odBoxOk 13
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_8 :
    m9aaa_07bba_odBoxOk 13
      ⟨64, 65, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_9 :
    m9aaa_07bba_odBoxOk 13
      ⟨65, 66, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_10 :
    m9aaa_07bba_odBoxOk 13
      ⟨33, 34, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_11 :
    m9aaa_07bba_odBoxOk 13
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_12 :
    m9aaa_07bba_odBoxOk 13
      ⟨35, 36, 2, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_13 :
    m9aaa_07bba_odBoxOk 13
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_14 :
    m9aaa_07bba_odBoxOk 13
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_15 :
    m9aaa_07bba_odBoxOk 13
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_16 :
    m9aaa_07bba_odBoxOk 13
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_17 :
    m9aaa_07bba_odBoxOk 13
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_18 :
    m9aaa_07bba_odBoxOk 13
      ⟨41, 43, 2, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_19 :
    m9aaa_07bba_odBoxOk 13
      ⟨43, 45, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_20 :
    m9aaa_07bba_odBoxOk 13
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_21 :
    m9aaa_07bba_odBoxOk 13
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_22 :
    m9aaa_07bba_odBoxOk 13
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_23 :
    m9aaa_07bba_odBoxOk 13
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_24 :
    m9aaa_07bba_odBoxOk 13
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_25 :
    m9aaa_07bba_odBoxOk 13
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_26 :
    m9aaa_07bba_odBoxOk 13
      ⟨57, 61, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_27 :
    m9aaa_07bba_odBoxOk 13
      ⟨61, 65, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_28 :
    m9aaa_07bba_odBoxOk 13
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_29 :
    m9aaa_07bba_odBoxOk 13
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_30 :
    m9aaa_07bba_odBoxOk 13
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_31 :
    m9aaa_07bba_odBoxOk 13
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_32 :
    m9aaa_07bba_odBoxOk 13
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_33 :
    m9aaa_07bba_odBoxOk 13
      ⟨85, 93, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od13_34 :
    m9aaa_07bba_odBoxOk 13
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9aaa_07bba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 13
      48 1 14 1 m9aaa_07bba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od13_34 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9aaa_07bba_od14_0 :
    m9aaa_07bba_odBoxOk 14
      ⟨120, 121, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_1 :
    m9aaa_07bba_odBoxOk 14
      ⟨121, 122, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_2 :
    m9aaa_07bba_odBoxOk 14
      ⟨122, 123, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_3 :
    m9aaa_07bba_odBoxOk 14
      ⟨123, 124, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_4 :
    m9aaa_07bba_odBoxOk 14
      ⟨62, 63, 4, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_5 :
    m9aaa_07bba_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_6 :
    m9aaa_07bba_odBoxOk 14
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_7 :
    m9aaa_07bba_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_8 :
    m9aaa_07bba_odBoxOk 14
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_9 :
    m9aaa_07bba_odBoxOk 14
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_10 :
    m9aaa_07bba_odBoxOk 14
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_11 :
    m9aaa_07bba_odBoxOk 14
      ⟨69, 70, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_12 :
    m9aaa_07bba_odBoxOk 14
      ⟨35, 36, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_13 :
    m9aaa_07bba_odBoxOk 14
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_14 :
    m9aaa_07bba_odBoxOk 14
      ⟨37, 38, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_15 :
    m9aaa_07bba_odBoxOk 14
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_16 :
    m9aaa_07bba_odBoxOk 14
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_17 :
    m9aaa_07bba_odBoxOk 14
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_18 :
    m9aaa_07bba_odBoxOk 14
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_19 :
    m9aaa_07bba_odBoxOk 14
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_20 :
    m9aaa_07bba_odBoxOk 14
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_21 :
    m9aaa_07bba_odBoxOk 14
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_22 :
    m9aaa_07bba_odBoxOk 14
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_23 :
    m9aaa_07bba_odBoxOk 14
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_24 :
    m9aaa_07bba_odBoxOk 14
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_25 :
    m9aaa_07bba_odBoxOk 14
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_26 :
    m9aaa_07bba_odBoxOk 14
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_27 :
    m9aaa_07bba_odBoxOk 14
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_28 :
    m9aaa_07bba_odBoxOk 14
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_29 :
    m9aaa_07bba_odBoxOk 14
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_30 :
    m9aaa_07bba_odBoxOk 14
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_31 :
    m9aaa_07bba_odBoxOk 14
      ⟨27, 28, 1, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_32 :
    m9aaa_07bba_odBoxOk 14
      ⟨28, 29, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_33 :
    m9aaa_07bba_odBoxOk 14
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_34 :
    m9aaa_07bba_odBoxOk 14
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_35 :
    m9aaa_07bba_odBoxOk 14
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_36 :
    m9aaa_07bba_odBoxOk 14
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_37 :
    m9aaa_07bba_odBoxOk 14
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_38 :
    m9aaa_07bba_odBoxOk 14
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_39 :
    m9aaa_07bba_odBoxOk 14
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_40 :
    m9aaa_07bba_odBoxOk 14
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_41 :
    m9aaa_07bba_odBoxOk 14
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_42 :
    m9aaa_07bba_odBoxOk 14
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_43 :
    m9aaa_07bba_odBoxOk 14
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_44 :
    m9aaa_07bba_odBoxOk 14
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_45 :
    m9aaa_07bba_odBoxOk 14
      ⟨41, 42, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_46 :
    m9aaa_07bba_odBoxOk 14
      ⟨42, 43, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_47 :
    m9aaa_07bba_odBoxOk 14
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_48 :
    m9aaa_07bba_odBoxOk 14
      ⟨44, 45, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_49 :
    m9aaa_07bba_odBoxOk 14
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od14_50 :
    m9aaa_07bba_odBoxOk 14
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9aaa_07bba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 14
      48 1 15 1 m9aaa_07bba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od14_50 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9aaa_07bba_od15_0 :
    m9aaa_07bba_odBoxOk 15
      ⟨64, 65, 4, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_1 :
    m9aaa_07bba_odBoxOk 15
      ⟨65, 66, 4, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_2 :
    m9aaa_07bba_odBoxOk 15
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_3 :
    m9aaa_07bba_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_4 :
    m9aaa_07bba_odBoxOk 15
      ⟨68, 69, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_5 :
    m9aaa_07bba_odBoxOk 15
      ⟨69, 70, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_6 :
    m9aaa_07bba_odBoxOk 15
      ⟨35, 36, 2, 31, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_7 :
    m9aaa_07bba_odBoxOk 15
      ⟨36, 37, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_8 :
    m9aaa_07bba_odBoxOk 15
      ⟨37, 38, 2, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_9 :
    m9aaa_07bba_odBoxOk 15
      ⟨38, 39, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_10 :
    m9aaa_07bba_odBoxOk 15
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_11 :
    m9aaa_07bba_odBoxOk 15
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_12 :
    m9aaa_07bba_odBoxOk 15
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_13 :
    m9aaa_07bba_odBoxOk 15
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_14 :
    m9aaa_07bba_odBoxOk 15
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_15 :
    m9aaa_07bba_odBoxOk 15
      ⟨22, 23, 1, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_16 :
    m9aaa_07bba_odBoxOk 15
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_17 :
    m9aaa_07bba_odBoxOk 15
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_18 :
    m9aaa_07bba_odBoxOk 15
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_19 :
    m9aaa_07bba_odBoxOk 15
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_20 :
    m9aaa_07bba_odBoxOk 15
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_21 :
    m9aaa_07bba_odBoxOk 15
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_22 :
    m9aaa_07bba_odBoxOk 15
      ⟨29, 31, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_23 :
    m9aaa_07bba_odBoxOk 15
      ⟨31, 33, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_24 :
    m9aaa_07bba_odBoxOk 15
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_25 :
    m9aaa_07bba_odBoxOk 15
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_26 :
    m9aaa_07bba_odBoxOk 15
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_27 :
    m9aaa_07bba_odBoxOk 15
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_28 :
    m9aaa_07bba_odBoxOk 15
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_29 :
    m9aaa_07bba_odBoxOk 15
      ⟨43, 47, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od15_30 :
    m9aaa_07bba_odBoxOk 15
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9aaa_07bba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 15
      48 1 16 1 m9aaa_07bba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od15_30 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
