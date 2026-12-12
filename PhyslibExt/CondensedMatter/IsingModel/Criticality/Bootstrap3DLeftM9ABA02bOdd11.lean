/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02bCore

/-!
# Mixed Odd Chunk 11 for `[0.5155,0.516]x[1.375625,1.377188]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..12]` for `m9aba_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_02b_od11_0 :
    m9aba_02b_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_1 :
    m9aba_02b_odBoxOk 11
      ⟨97, 98, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_2 :
    m9aba_02b_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_3 :
    m9aba_02b_odBoxOk 11
      ⟨99, 100, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_4 :
    m9aba_02b_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_5 :
    m9aba_02b_odBoxOk 11
      ⟨101, 102, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_6 :
    m9aba_02b_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_7 :
    m9aba_02b_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_8 :
    m9aba_02b_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_9 :
    m9aba_02b_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_10 :
    m9aba_02b_odBoxOk 11
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_11 :
    m9aba_02b_odBoxOk 11
      ⟨107, 109, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_12 :
    m9aba_02b_odBoxOk 11
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_13 :
    m9aba_02b_odBoxOk 11
      ⟨111, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_14 :
    m9aba_02b_odBoxOk 11
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_15 :
    m9aba_02b_odBoxOk 11
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_16 :
    m9aba_02b_odBoxOk 11
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_17 :
    m9aba_02b_odBoxOk 11
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_18 :
    m9aba_02b_odBoxOk 11
      ⟨121, 123, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_19 :
    m9aba_02b_odBoxOk 11
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_20 :
    m9aba_02b_odBoxOk 11
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_21 :
    m9aba_02b_odBoxOk 11
      ⟨127, 129, 8, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_22 :
    m9aba_02b_odBoxOk 11
      ⟨129, 133, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_23 :
    m9aba_02b_odBoxOk 11
      ⟨133, 137, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_24 :
    m9aba_02b_odBoxOk 11
      ⟨137, 141, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_25 :
    m9aba_02b_odBoxOk 11
      ⟨141, 145, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_26 :
    m9aba_02b_odBoxOk 11
      ⟨145, 149, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_27 :
    m9aba_02b_odBoxOk 11
      ⟨149, 153, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_28 :
    m9aba_02b_odBoxOk 11
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_29 :
    m9aba_02b_odBoxOk 11
      ⟨157, 161, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_30 :
    m9aba_02b_odBoxOk 11
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_31 :
    m9aba_02b_odBoxOk 11
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_32 :
    m9aba_02b_odBoxOk 11
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_33 :
    m9aba_02b_odBoxOk 11
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_34 :
    m9aba_02b_odBoxOk 11
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_35 :
    m9aba_02b_odBoxOk 11
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_36 :
    m9aba_02b_odBoxOk 11
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_37 :
    m9aba_02b_odBoxOk 11
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_38 :
    m9aba_02b_odBoxOk 11
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_39 :
    m9aba_02b_odBoxOk 11
      ⟨197, 205, 8, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_40 :
    m9aba_02b_odBoxOk 11
      ⟨205, 213, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_41 :
    m9aba_02b_odBoxOk 11
      ⟨213, 221, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_42 :
    m9aba_02b_odBoxOk 11
      ⟨221, 229, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_43 :
    m9aba_02b_odBoxOk 11
      ⟨229, 237, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_44 :
    m9aba_02b_odBoxOk 11
      ⟨237, 245, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_45 :
    m9aba_02b_odBoxOk 11
      ⟨245, 253, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_46 :
    m9aba_02b_odBoxOk 11
      ⟨253, 261, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_47 :
    m9aba_02b_odBoxOk 11
      ⟨261, 269, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_48 :
    m9aba_02b_odBoxOk 11
      ⟨269, 277, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_49 :
    m9aba_02b_odBoxOk 11
      ⟨277, 285, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_50 :
    m9aba_02b_odBoxOk 11
      ⟨285, 293, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_51 :
    m9aba_02b_odBoxOk 11
      ⟨293, 309, 8, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_52 :
    m9aba_02b_odBoxOk 11
      ⟨309, 325, 8, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_53 :
    m9aba_02b_odBoxOk 11
      ⟨325, 341, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_54 :
    m9aba_02b_odBoxOk 11
      ⟨341, 357, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_55 :
    m9aba_02b_odBoxOk 11
      ⟨714, 741, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od11_56 :
    m9aba_02b_odBoxOk 11
      ⟨741, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9aba_02b_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02b_pPos m9aba_02b_pNeg m9aba_02b_pPosCol m9aba_02b_pNegCol
      8248 8256 22010 22035 16000 11
      48 1 12 1 m9aba_02b_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od11_56 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9aba_02b_od12_0 :
    m9aba_02b_odBoxOk 12
      ⟨104, 105, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_1 :
    m9aba_02b_odBoxOk 12
      ⟨105, 106, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_2 :
    m9aba_02b_odBoxOk 12
      ⟨106, 107, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_3 :
    m9aba_02b_odBoxOk 12
      ⟨107, 108, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_4 :
    m9aba_02b_odBoxOk 12
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_5 :
    m9aba_02b_odBoxOk 12
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_6 :
    m9aba_02b_odBoxOk 12
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_7 :
    m9aba_02b_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_8 :
    m9aba_02b_odBoxOk 12
      ⟨56, 57, 4, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_9 :
    m9aba_02b_odBoxOk 12
      ⟨57, 58, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_10 :
    m9aba_02b_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_11 :
    m9aba_02b_odBoxOk 12
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_12 :
    m9aba_02b_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_13 :
    m9aba_02b_odBoxOk 12
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_14 :
    m9aba_02b_odBoxOk 12
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_15 :
    m9aba_02b_odBoxOk 12
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_16 :
    m9aba_02b_odBoxOk 12
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_17 :
    m9aba_02b_odBoxOk 12
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_18 :
    m9aba_02b_odBoxOk 12
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_19 :
    m9aba_02b_odBoxOk 12
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_20 :
    m9aba_02b_odBoxOk 12
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_21 :
    m9aba_02b_odBoxOk 12
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_22 :
    m9aba_02b_odBoxOk 12
      ⟨36, 37, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_23 :
    m9aba_02b_odBoxOk 12
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_24 :
    m9aba_02b_odBoxOk 12
      ⟨38, 39, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_25 :
    m9aba_02b_odBoxOk 12
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_26 :
    m9aba_02b_odBoxOk 12
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_27 :
    m9aba_02b_odBoxOk 12
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_28 :
    m9aba_02b_odBoxOk 12
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_29 :
    m9aba_02b_odBoxOk 12
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_30 :
    m9aba_02b_odBoxOk 12
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_31 :
    m9aba_02b_odBoxOk 12
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_32 :
    m9aba_02b_odBoxOk 12
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_33 :
    m9aba_02b_odBoxOk 12
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_34 :
    m9aba_02b_odBoxOk 12
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_35 :
    m9aba_02b_odBoxOk 12
      ⟨49, 51, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_36 :
    m9aba_02b_odBoxOk 12
      ⟨51, 53, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_37 :
    m9aba_02b_odBoxOk 12
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_38 :
    m9aba_02b_odBoxOk 12
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_39 :
    m9aba_02b_odBoxOk 12
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_40 :
    m9aba_02b_odBoxOk 12
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_41 :
    m9aba_02b_odBoxOk 12
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_42 :
    m9aba_02b_odBoxOk 12
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_43 :
    m9aba_02b_odBoxOk 12
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_44 :
    m9aba_02b_odBoxOk 12
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_45 :
    m9aba_02b_odBoxOk 12
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_46 :
    m9aba_02b_odBoxOk 12
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_47 :
    m9aba_02b_odBoxOk 12
      ⟨73, 75, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_48 :
    m9aba_02b_odBoxOk 12
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_49 :
    m9aba_02b_odBoxOk 12
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_50 :
    m9aba_02b_odBoxOk 12
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_51 :
    m9aba_02b_odBoxOk 12
      ⟨81, 83, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_52 :
    m9aba_02b_odBoxOk 12
      ⟨83, 87, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_53 :
    m9aba_02b_odBoxOk 12
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_54 :
    m9aba_02b_odBoxOk 12
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od12_55 :
    m9aba_02b_odBoxOk 12
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9aba_02b_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02b_pPos m9aba_02b_pNeg m9aba_02b_pPosCol m9aba_02b_pNegCol
      8248 8256 22010 22035 16000 12
      48 1 13 1 m9aba_02b_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od12_55 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
