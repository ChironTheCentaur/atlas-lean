/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B18bbaCore

/-!
# Mixed Odd Chunk 10 for `[0.51125,0.512]x[1.2425,1.24375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..14]` for `m5b_18bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_18bba_od11_0 :
    m5b_18bba_odBoxOk 11
      ⟨48, 49, 4, 36, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_1 :
    m5b_18bba_odBoxOk 11
      ⟨98, 99, 8, 36, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_2 :
    m5b_18bba_odBoxOk 11
      ⟨99, 100, 8, 36, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_3 :
    m5b_18bba_odBoxOk 11
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_4 :
    m5b_18bba_odBoxOk 11
      ⟨101, 102, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_5 :
    m5b_18bba_odBoxOk 11
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_6 :
    m5b_18bba_odBoxOk 11
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_7 :
    m5b_18bba_odBoxOk 11
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_8 :
    m5b_18bba_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_9 :
    m5b_18bba_odBoxOk 11
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_10 :
    m5b_18bba_odBoxOk 11
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_11 :
    m5b_18bba_odBoxOk 11
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_12 :
    m5b_18bba_odBoxOk 11
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_13 :
    m5b_18bba_odBoxOk 11
      ⟨55, 56, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_14 :
    m5b_18bba_odBoxOk 11
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_15 :
    m5b_18bba_odBoxOk 11
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_16 :
    m5b_18bba_odBoxOk 11
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_17 :
    m5b_18bba_odBoxOk 11
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_18 :
    m5b_18bba_odBoxOk 11
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_19 :
    m5b_18bba_odBoxOk 11
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_20 :
    m5b_18bba_odBoxOk 11
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_21 :
    m5b_18bba_odBoxOk 11
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_22 :
    m5b_18bba_odBoxOk 11
      ⟨32, 33, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_23 :
    m5b_18bba_odBoxOk 11
      ⟨33, 34, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_24 :
    m5b_18bba_odBoxOk 11
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_25 :
    m5b_18bba_odBoxOk 11
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_26 :
    m5b_18bba_odBoxOk 11
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_27 :
    m5b_18bba_odBoxOk 11
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_28 :
    m5b_18bba_odBoxOk 11
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_29 :
    m5b_18bba_odBoxOk 11
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_30 :
    m5b_18bba_odBoxOk 11
      ⟨40, 41, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_31 :
    m5b_18bba_odBoxOk 11
      ⟨41, 43, 2, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_32 :
    m5b_18bba_odBoxOk 11
      ⟨43, 45, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_33 :
    m5b_18bba_odBoxOk 11
      ⟨45, 47, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_34 :
    m5b_18bba_odBoxOk 11
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_35 :
    m5b_18bba_odBoxOk 11
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_36 :
    m5b_18bba_odBoxOk 11
      ⟨51, 53, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_37 :
    m5b_18bba_odBoxOk 11
      ⟨53, 55, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_38 :
    m5b_18bba_odBoxOk 11
      ⟨55, 57, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_39 :
    m5b_18bba_odBoxOk 11
      ⟨57, 59, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_40 :
    m5b_18bba_odBoxOk 11
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_41 :
    m5b_18bba_odBoxOk 11
      ⟨61, 65, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_42 :
    m5b_18bba_odBoxOk 11
      ⟨65, 69, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_43 :
    m5b_18bba_odBoxOk 11
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_44 :
    m5b_18bba_odBoxOk 11
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_45 :
    m5b_18bba_odBoxOk 11
      ⟨77, 81, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_46 :
    m5b_18bba_odBoxOk 11
      ⟨81, 85, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_47 :
    m5b_18bba_odBoxOk 11
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_48 :
    m5b_18bba_odBoxOk 11
      ⟨178, 185, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od11_49 :
    m5b_18bba_odBoxOk 11
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5b_18bba_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bba_pPos m5b_18bba_pNeg m5b_18bba_pPosCol m5b_18bba_pNegCol
      2045 2048 4970 4975 4000 11
      48 1 12 1 m5b_18bba_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od11_49 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_18bba_od12_0 :
    m5b_18bba_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_1 :
    m5b_18bba_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_2 :
    m5b_18bba_odBoxOk 12
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_3 :
    m5b_18bba_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_4 :
    m5b_18bba_odBoxOk 12
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_5 :
    m5b_18bba_odBoxOk 12
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_6 :
    m5b_18bba_odBoxOk 12
      ⟨29, 30, 2, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_7 :
    m5b_18bba_odBoxOk 12
      ⟨30, 31, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_8 :
    m5b_18bba_odBoxOk 12
      ⟨31, 32, 2, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_9 :
    m5b_18bba_odBoxOk 12
      ⟨32, 33, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_10 :
    m5b_18bba_odBoxOk 12
      ⟨33, 34, 2, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_11 :
    m5b_18bba_odBoxOk 12
      ⟨34, 35, 2, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_12 :
    m5b_18bba_odBoxOk 12
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_13 :
    m5b_18bba_odBoxOk 12
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_14 :
    m5b_18bba_odBoxOk 12
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_15 :
    m5b_18bba_odBoxOk 12
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_16 :
    m5b_18bba_odBoxOk 12
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_17 :
    m5b_18bba_odBoxOk 12
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_18 :
    m5b_18bba_odBoxOk 12
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_19 :
    m5b_18bba_odBoxOk 12
      ⟨21, 22, 1, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_20 :
    m5b_18bba_odBoxOk 12
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_21 :
    m5b_18bba_odBoxOk 12
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_22 :
    m5b_18bba_odBoxOk 12
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_23 :
    m5b_18bba_odBoxOk 12
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_24 :
    m5b_18bba_odBoxOk 12
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_25 :
    m5b_18bba_odBoxOk 12
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_26 :
    m5b_18bba_odBoxOk 12
      ⟨28, 29, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_27 :
    m5b_18bba_odBoxOk 12
      ⟨29, 30, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_28 :
    m5b_18bba_odBoxOk 12
      ⟨30, 32, 1, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_29 :
    m5b_18bba_odBoxOk 12
      ⟨32, 34, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_30 :
    m5b_18bba_odBoxOk 12
      ⟨34, 36, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_31 :
    m5b_18bba_odBoxOk 12
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_32 :
    m5b_18bba_odBoxOk 12
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_33 :
    m5b_18bba_odBoxOk 12
      ⟨40, 42, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_34 :
    m5b_18bba_odBoxOk 12
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_35 :
    m5b_18bba_odBoxOk 12
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od12_36 :
    m5b_18bba_odBoxOk 12
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5b_18bba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bba_pPos m5b_18bba_pNeg m5b_18bba_pPosCol m5b_18bba_pNegCol
      2045 2048 4970 4975 4000 12
      48 1 13 1 m5b_18bba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od12_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_18bba_od13_0 :
    m5b_18bba_odBoxOk 13
      ⟨56, 57, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_1 :
    m5b_18bba_odBoxOk 13
      ⟨57, 58, 4, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_2 :
    m5b_18bba_odBoxOk 13
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_3 :
    m5b_18bba_odBoxOk 13
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_4 :
    m5b_18bba_odBoxOk 13
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_5 :
    m5b_18bba_odBoxOk 13
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_6 :
    m5b_18bba_odBoxOk 13
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_7 :
    m5b_18bba_odBoxOk 13
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_8 :
    m5b_18bba_odBoxOk 13
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_9 :
    m5b_18bba_odBoxOk 13
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_10 :
    m5b_18bba_odBoxOk 13
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_11 :
    m5b_18bba_odBoxOk 13
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_12 :
    m5b_18bba_odBoxOk 13
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_13 :
    m5b_18bba_odBoxOk 13
      ⟨69, 70, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_14 :
    m5b_18bba_odBoxOk 13
      ⟨70, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_15 :
    m5b_18bba_odBoxOk 13
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_16 :
    m5b_18bba_odBoxOk 13
      ⟨73, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_17 :
    m5b_18bba_odBoxOk 13
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_18 :
    m5b_18bba_odBoxOk 13
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_19 :
    m5b_18bba_odBoxOk 13
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_20 :
    m5b_18bba_odBoxOk 13
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_21 :
    m5b_18bba_odBoxOk 13
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_22 :
    m5b_18bba_odBoxOk 13
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_23 :
    m5b_18bba_odBoxOk 13
      ⟨87, 91, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_24 :
    m5b_18bba_odBoxOk 13
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_25 :
    m5b_18bba_odBoxOk 13
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_26 :
    m5b_18bba_odBoxOk 13
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_27 :
    m5b_18bba_odBoxOk 13
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_28 :
    m5b_18bba_odBoxOk 13
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_29 :
    m5b_18bba_odBoxOk 13
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_30 :
    m5b_18bba_odBoxOk 13
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_31 :
    m5b_18bba_odBoxOk 13
      ⟨119, 123, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_32 :
    m5b_18bba_odBoxOk 13
      ⟨123, 131, 4, 18, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_33 :
    m5b_18bba_odBoxOk 13
      ⟨131, 139, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_34 :
    m5b_18bba_odBoxOk 13
      ⟨139, 147, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_35 :
    m5b_18bba_odBoxOk 13
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_36 :
    m5b_18bba_odBoxOk 13
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_37 :
    m5b_18bba_odBoxOk 13
      ⟨163, 171, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_38 :
    m5b_18bba_odBoxOk 13
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od13_39 :
    m5b_18bba_odBoxOk 13
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m5b_18bba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bba_pPos m5b_18bba_pNeg m5b_18bba_pPosCol m5b_18bba_pNegCol
      2045 2048 4970 4975 4000 13
      48 1 14 1 m5b_18bba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od13_39 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_18bba_od14_0 :
    m5b_18bba_odBoxOk 14
      ⟨60, 61, 4, 33, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_1 :
    m5b_18bba_odBoxOk 14
      ⟨61, 62, 4, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_2 :
    m5b_18bba_odBoxOk 14
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_3 :
    m5b_18bba_odBoxOk 14
      ⟨63, 65, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_4 :
    m5b_18bba_odBoxOk 14
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_5 :
    m5b_18bba_odBoxOk 14
      ⟨67, 69, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_6 :
    m5b_18bba_odBoxOk 14
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_7 :
    m5b_18bba_odBoxOk 14
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_8 :
    m5b_18bba_odBoxOk 14
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_9 :
    m5b_18bba_odBoxOk 14
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_10 :
    m5b_18bba_odBoxOk 14
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_11 :
    m5b_18bba_odBoxOk 14
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_12 :
    m5b_18bba_odBoxOk 14
      ⟨81, 85, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_13 :
    m5b_18bba_odBoxOk 14
      ⟨85, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_14 :
    m5b_18bba_odBoxOk 14
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_15 :
    m5b_18bba_odBoxOk 14
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_16 :
    m5b_18bba_odBoxOk 14
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_17 :
    m5b_18bba_odBoxOk 14
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_18 :
    m5b_18bba_odBoxOk 14
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_19 :
    m5b_18bba_odBoxOk 14
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_20 :
    m5b_18bba_odBoxOk 14
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_21 :
    m5b_18bba_odBoxOk 14
      ⟨117, 121, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_22 :
    m5b_18bba_odBoxOk 14
      ⟨121, 125, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_23 :
    m5b_18bba_odBoxOk 14
      ⟨125, 133, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_24 :
    m5b_18bba_odBoxOk 14
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_25 :
    m5b_18bba_odBoxOk 14
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_26 :
    m5b_18bba_odBoxOk 14
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_27 :
    m5b_18bba_odBoxOk 14
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_28 :
    m5b_18bba_odBoxOk 14
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_29 :
    m5b_18bba_odBoxOk 14
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od14_30 :
    m5b_18bba_odBoxOk 14
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_18bba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bba_pPos m5b_18bba_pNeg m5b_18bba_pPosCol m5b_18bba_pNegCol
      2045 2048 4970 4975 4000 14
      48 1 15 1 m5b_18bba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od14_30 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
