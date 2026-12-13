/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB00aCore

/-!
# Mixed Odd Chunk 11 for `[0.515,0.5155]x[1.36625,1.367813]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..12]` for `m9aab_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aab_00a_od11_0 :
    m9aab_00a_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_1 :
    m9aab_00a_odBoxOk 11
      ⟨97, 98, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_2 :
    m9aab_00a_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_3 :
    m9aab_00a_odBoxOk 11
      ⟨99, 100, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_4 :
    m9aab_00a_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_5 :
    m9aab_00a_odBoxOk 11
      ⟨101, 102, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_6 :
    m9aab_00a_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_7 :
    m9aab_00a_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_8 :
    m9aab_00a_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_9 :
    m9aab_00a_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_10 :
    m9aab_00a_odBoxOk 11
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_11 :
    m9aab_00a_odBoxOk 11
      ⟨107, 109, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_12 :
    m9aab_00a_odBoxOk 11
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_13 :
    m9aab_00a_odBoxOk 11
      ⟨111, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_14 :
    m9aab_00a_odBoxOk 11
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_15 :
    m9aab_00a_odBoxOk 11
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_16 :
    m9aab_00a_odBoxOk 11
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_17 :
    m9aab_00a_odBoxOk 11
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_18 :
    m9aab_00a_odBoxOk 11
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_19 :
    m9aab_00a_odBoxOk 11
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_20 :
    m9aab_00a_odBoxOk 11
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_21 :
    m9aab_00a_odBoxOk 11
      ⟨127, 131, 8, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_22 :
    m9aab_00a_odBoxOk 11
      ⟨131, 135, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_23 :
    m9aab_00a_odBoxOk 11
      ⟨135, 139, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_24 :
    m9aab_00a_odBoxOk 11
      ⟨139, 143, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_25 :
    m9aab_00a_odBoxOk 11
      ⟨143, 147, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_26 :
    m9aab_00a_odBoxOk 11
      ⟨147, 151, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_27 :
    m9aab_00a_odBoxOk 11
      ⟨151, 155, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_28 :
    m9aab_00a_odBoxOk 11
      ⟨155, 159, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_29 :
    m9aab_00a_odBoxOk 11
      ⟨159, 163, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_30 :
    m9aab_00a_odBoxOk 11
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_31 :
    m9aab_00a_odBoxOk 11
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_32 :
    m9aab_00a_odBoxOk 11
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_33 :
    m9aab_00a_odBoxOk 11
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_34 :
    m9aab_00a_odBoxOk 11
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_35 :
    m9aab_00a_odBoxOk 11
      ⟨183, 191, 8, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_36 :
    m9aab_00a_odBoxOk 11
      ⟨191, 199, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_37 :
    m9aab_00a_odBoxOk 11
      ⟨199, 207, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_38 :
    m9aab_00a_odBoxOk 11
      ⟨207, 215, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_39 :
    m9aab_00a_odBoxOk 11
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_40 :
    m9aab_00a_odBoxOk 11
      ⟨223, 231, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_41 :
    m9aab_00a_odBoxOk 11
      ⟨231, 239, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_42 :
    m9aab_00a_odBoxOk 11
      ⟨239, 247, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_43 :
    m9aab_00a_odBoxOk 11
      ⟨247, 255, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_44 :
    m9aab_00a_odBoxOk 11
      ⟨255, 263, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_45 :
    m9aab_00a_odBoxOk 11
      ⟨263, 271, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_46 :
    m9aab_00a_odBoxOk 11
      ⟨271, 287, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_47 :
    m9aab_00a_odBoxOk 11
      ⟨287, 303, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_48 :
    m9aab_00a_odBoxOk 11
      ⟨303, 319, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_49 :
    m9aab_00a_odBoxOk 11
      ⟨319, 335, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_50 :
    m9aab_00a_odBoxOk 11
      ⟨335, 351, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_51 :
    m9aab_00a_odBoxOk 11
      ⟨351, 367, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od11_52 :
    m9aab_00a_odBoxOk 11
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9aab_00a_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_00a_pPos m9aab_00a_pNeg m9aab_00a_pPosCol m9aab_00a_pNegCol
      8240 8248 21860 21885 16000 11
      48 1 12 1 m9aab_00a_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od11_52 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9aab_00a_od12_0 :
    m9aab_00a_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_1 :
    m9aab_00a_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_2 :
    m9aab_00a_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_3 :
    m9aab_00a_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_4 :
    m9aab_00a_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_5 :
    m9aab_00a_odBoxOk 12
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_6 :
    m9aab_00a_odBoxOk 12
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_7 :
    m9aab_00a_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_8 :
    m9aab_00a_odBoxOk 12
      ⟨112, 113, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_9 :
    m9aab_00a_odBoxOk 12
      ⟨113, 114, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_10 :
    m9aab_00a_odBoxOk 12
      ⟨57, 58, 4, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_11 :
    m9aab_00a_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_12 :
    m9aab_00a_odBoxOk 12
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_13 :
    m9aab_00a_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_14 :
    m9aab_00a_odBoxOk 12
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_15 :
    m9aab_00a_odBoxOk 12
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_16 :
    m9aab_00a_odBoxOk 12
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_17 :
    m9aab_00a_odBoxOk 12
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_18 :
    m9aab_00a_odBoxOk 12
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_19 :
    m9aab_00a_odBoxOk 12
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_20 :
    m9aab_00a_odBoxOk 12
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_21 :
    m9aab_00a_odBoxOk 12
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_22 :
    m9aab_00a_odBoxOk 12
      ⟨69, 71, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_23 :
    m9aab_00a_odBoxOk 12
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_24 :
    m9aab_00a_odBoxOk 12
      ⟨73, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_25 :
    m9aab_00a_odBoxOk 12
      ⟨75, 77, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_26 :
    m9aab_00a_odBoxOk 12
      ⟨77, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_27 :
    m9aab_00a_odBoxOk 12
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_28 :
    m9aab_00a_odBoxOk 12
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_29 :
    m9aab_00a_odBoxOk 12
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_30 :
    m9aab_00a_odBoxOk 12
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_31 :
    m9aab_00a_odBoxOk 12
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_32 :
    m9aab_00a_odBoxOk 12
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_33 :
    m9aab_00a_odBoxOk 12
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_34 :
    m9aab_00a_odBoxOk 12
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_35 :
    m9aab_00a_odBoxOk 12
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_36 :
    m9aab_00a_odBoxOk 12
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_37 :
    m9aab_00a_odBoxOk 12
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_38 :
    m9aab_00a_odBoxOk 12
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_39 :
    m9aab_00a_odBoxOk 12
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_40 :
    m9aab_00a_odBoxOk 12
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_41 :
    m9aab_00a_odBoxOk 12
      ⟨107, 111, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_42 :
    m9aab_00a_odBoxOk 12
      ⟨111, 115, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_43 :
    m9aab_00a_odBoxOk 12
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_44 :
    m9aab_00a_odBoxOk 12
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_45 :
    m9aab_00a_odBoxOk 12
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_46 :
    m9aab_00a_odBoxOk 12
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_47 :
    m9aab_00a_odBoxOk 12
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_48 :
    m9aab_00a_odBoxOk 12
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_49 :
    m9aab_00a_odBoxOk 12
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_50 :
    m9aab_00a_odBoxOk 12
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_51 :
    m9aab_00a_odBoxOk 12
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_52 :
    m9aab_00a_odBoxOk 12
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_53 :
    m9aab_00a_odBoxOk 12
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_54 :
    m9aab_00a_odBoxOk 12
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_55 :
    m9aab_00a_odBoxOk 12
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_56 :
    m9aab_00a_odBoxOk 12
      ⟨167, 171, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_57 :
    m9aab_00a_odBoxOk 12
      ⟨171, 175, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_58 :
    m9aab_00a_odBoxOk 12
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_59 :
    m9aab_00a_odBoxOk 12
      ⟨179, 183, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_60 :
    m9aab_00a_odBoxOk 12
      ⟨183, 191, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od12_61 :
    m9aab_00a_odBoxOk 12
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9aab_00a_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_00a_pPos m9aab_00a_pNeg m9aab_00a_pPosCol m9aab_00a_pNegCol
      8240 8248 21860 21885 16000 12
      48 1 13 1 m9aab_00a_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_00a_od12_61 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
