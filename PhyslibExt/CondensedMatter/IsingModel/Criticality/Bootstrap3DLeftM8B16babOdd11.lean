/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16babCore

/-!
# Mixed Odd Chunk 11 for `[0.5165,0.517]x[1.2825,1.28375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..12]` for `m8b_16bab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16bab_od11_0 :
    m8b_16bab_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_1 :
    m8b_16bab_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_2 :
    m8b_16bab_odBoxOk 11
      ⟨98, 99, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_3 :
    m8b_16bab_odBoxOk 11
      ⟨99, 100, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_4 :
    m8b_16bab_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_5 :
    m8b_16bab_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_6 :
    m8b_16bab_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_7 :
    m8b_16bab_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_8 :
    m8b_16bab_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_9 :
    m8b_16bab_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_10 :
    m8b_16bab_odBoxOk 11
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_11 :
    m8b_16bab_odBoxOk 11
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_12 :
    m8b_16bab_odBoxOk 11
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_13 :
    m8b_16bab_odBoxOk 11
      ⟨109, 111, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_14 :
    m8b_16bab_odBoxOk 11
      ⟨111, 113, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_15 :
    m8b_16bab_odBoxOk 11
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_16 :
    m8b_16bab_odBoxOk 11
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_17 :
    m8b_16bab_odBoxOk 11
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_18 :
    m8b_16bab_odBoxOk 11
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_19 :
    m8b_16bab_odBoxOk 11
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_20 :
    m8b_16bab_odBoxOk 11
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_21 :
    m8b_16bab_odBoxOk 11
      ⟨125, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_22 :
    m8b_16bab_odBoxOk 11
      ⟨127, 129, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_23 :
    m8b_16bab_odBoxOk 11
      ⟨129, 133, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_24 :
    m8b_16bab_odBoxOk 11
      ⟨133, 137, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_25 :
    m8b_16bab_odBoxOk 11
      ⟨137, 141, 8, 31, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_26 :
    m8b_16bab_odBoxOk 11
      ⟨141, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_27 :
    m8b_16bab_odBoxOk 11
      ⟨145, 149, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_28 :
    m8b_16bab_odBoxOk 11
      ⟨149, 153, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_29 :
    m8b_16bab_odBoxOk 11
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_30 :
    m8b_16bab_odBoxOk 11
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_31 :
    m8b_16bab_odBoxOk 11
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_32 :
    m8b_16bab_odBoxOk 11
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_33 :
    m8b_16bab_odBoxOk 11
      ⟨169, 177, 8, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_34 :
    m8b_16bab_odBoxOk 11
      ⟨177, 185, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_35 :
    m8b_16bab_odBoxOk 11
      ⟨185, 193, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_36 :
    m8b_16bab_odBoxOk 11
      ⟨193, 201, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_37 :
    m8b_16bab_odBoxOk 11
      ⟨201, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_38 :
    m8b_16bab_odBoxOk 11
      ⟨209, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_39 :
    m8b_16bab_odBoxOk 11
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_40 :
    m8b_16bab_odBoxOk 11
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_41 :
    m8b_16bab_odBoxOk 11
      ⟨233, 241, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_42 :
    m8b_16bab_odBoxOk 11
      ⟨241, 249, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_43 :
    m8b_16bab_odBoxOk 11
      ⟨249, 265, 8, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_44 :
    m8b_16bab_odBoxOk 11
      ⟨265, 281, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_45 :
    m8b_16bab_odBoxOk 11
      ⟨281, 297, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_46 :
    m8b_16bab_odBoxOk 11
      ⟨297, 313, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_47 :
    m8b_16bab_odBoxOk 11
      ⟨313, 329, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_48 :
    m8b_16bab_odBoxOk 11
      ⟨329, 345, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_49 :
    m8b_16bab_odBoxOk 11
      ⟨345, 361, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od11_50 :
    m8b_16bab_odBoxOk 11
      ⟨361, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16bab_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_pPos m8b_16bab_pNeg m8b_16bab_pPosCol m8b_16bab_pNegCol
      2066 2068 5130 5135 4000 11
      48 1 12 1 m8b_16bab_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od11_50 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16bab_od12_0 :
    m8b_16bab_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_1 :
    m8b_16bab_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_2 :
    m8b_16bab_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_3 :
    m8b_16bab_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_4 :
    m8b_16bab_odBoxOk 12
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_5 :
    m8b_16bab_odBoxOk 12
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_6 :
    m8b_16bab_odBoxOk 12
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_7 :
    m8b_16bab_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_8 :
    m8b_16bab_odBoxOk 12
      ⟨112, 113, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_9 :
    m8b_16bab_odBoxOk 12
      ⟨113, 114, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_10 :
    m8b_16bab_odBoxOk 12
      ⟨57, 58, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_11 :
    m8b_16bab_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_12 :
    m8b_16bab_odBoxOk 12
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_13 :
    m8b_16bab_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_14 :
    m8b_16bab_odBoxOk 12
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_15 :
    m8b_16bab_odBoxOk 12
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_16 :
    m8b_16bab_odBoxOk 12
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_17 :
    m8b_16bab_odBoxOk 12
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_18 :
    m8b_16bab_odBoxOk 12
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_19 :
    m8b_16bab_odBoxOk 12
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_20 :
    m8b_16bab_odBoxOk 12
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_21 :
    m8b_16bab_odBoxOk 12
      ⟨68, 69, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_22 :
    m8b_16bab_odBoxOk 12
      ⟨69, 70, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_23 :
    m8b_16bab_odBoxOk 12
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_24 :
    m8b_16bab_odBoxOk 12
      ⟨71, 72, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_25 :
    m8b_16bab_odBoxOk 12
      ⟨36, 37, 2, 30, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_26 :
    m8b_16bab_odBoxOk 12
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_27 :
    m8b_16bab_odBoxOk 12
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_28 :
    m8b_16bab_odBoxOk 12
      ⟨39, 40, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_29 :
    m8b_16bab_odBoxOk 12
      ⟨40, 41, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_30 :
    m8b_16bab_odBoxOk 12
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_31 :
    m8b_16bab_odBoxOk 12
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_32 :
    m8b_16bab_odBoxOk 12
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_33 :
    m8b_16bab_odBoxOk 12
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_34 :
    m8b_16bab_odBoxOk 12
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_35 :
    m8b_16bab_odBoxOk 12
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_36 :
    m8b_16bab_odBoxOk 12
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_37 :
    m8b_16bab_odBoxOk 12
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_38 :
    m8b_16bab_odBoxOk 12
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_39 :
    m8b_16bab_odBoxOk 12
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_40 :
    m8b_16bab_odBoxOk 12
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_41 :
    m8b_16bab_odBoxOk 12
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_42 :
    m8b_16bab_odBoxOk 12
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_43 :
    m8b_16bab_odBoxOk 12
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_44 :
    m8b_16bab_odBoxOk 12
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_45 :
    m8b_16bab_odBoxOk 12
      ⟨28, 29, 1, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_46 :
    m8b_16bab_odBoxOk 12
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_47 :
    m8b_16bab_odBoxOk 12
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_48 :
    m8b_16bab_odBoxOk 12
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_49 :
    m8b_16bab_odBoxOk 12
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_50 :
    m8b_16bab_odBoxOk 12
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_51 :
    m8b_16bab_odBoxOk 12
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_52 :
    m8b_16bab_odBoxOk 12
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_53 :
    m8b_16bab_odBoxOk 12
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_54 :
    m8b_16bab_odBoxOk 12
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_55 :
    m8b_16bab_odBoxOk 12
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_56 :
    m8b_16bab_odBoxOk 12
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_57 :
    m8b_16bab_odBoxOk 12
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_58 :
    m8b_16bab_odBoxOk 12
      ⟨41, 42, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_59 :
    m8b_16bab_odBoxOk 12
      ⟨42, 43, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_60 :
    m8b_16bab_odBoxOk 12
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_61 :
    m8b_16bab_odBoxOk 12
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od12_62 :
    m8b_16bab_odBoxOk 12
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16bab_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_pPos m8b_16bab_pNeg m8b_16bab_pPosCol m8b_16bab_pNegCol
      2066 2068 5130 5135 4000 12
      48 1 13 1 m8b_16bab_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od12_62 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
