/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C00bCore

/-!
# Mixed Odd Chunk 11 for `[0.517175,0.51735]x[1.3986,1.3988]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..12]` for `b6r4c_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4c_00b_od11_0 :
    b6r4c_00b_odBoxOk 11
      ⟨96, 97, 8, 36, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_1 :
    b6r4c_00b_odBoxOk 11
      ⟨97, 98, 8, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_2 :
    b6r4c_00b_odBoxOk 11
      ⟨98, 99, 8, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_3 :
    b6r4c_00b_odBoxOk 11
      ⟨99, 100, 8, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_4 :
    b6r4c_00b_odBoxOk 11
      ⟨100, 101, 8, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_5 :
    b6r4c_00b_odBoxOk 11
      ⟨101, 102, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_6 :
    b6r4c_00b_odBoxOk 11
      ⟨102, 103, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_7 :
    b6r4c_00b_odBoxOk 11
      ⟨103, 104, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_8 :
    b6r4c_00b_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_9 :
    b6r4c_00b_odBoxOk 11
      ⟨105, 106, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_10 :
    b6r4c_00b_odBoxOk 11
      ⟨106, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_11 :
    b6r4c_00b_odBoxOk 11
      ⟨107, 108, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_12 :
    b6r4c_00b_odBoxOk 11
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_13 :
    b6r4c_00b_odBoxOk 11
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_14 :
    b6r4c_00b_odBoxOk 11
      ⟨55, 56, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_15 :
    b6r4c_00b_odBoxOk 11
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_16 :
    b6r4c_00b_odBoxOk 11
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_17 :
    b6r4c_00b_odBoxOk 11
      ⟨58, 59, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_18 :
    b6r4c_00b_odBoxOk 11
      ⟨59, 60, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_19 :
    b6r4c_00b_odBoxOk 11
      ⟨60, 61, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_20 :
    b6r4c_00b_odBoxOk 11
      ⟨61, 62, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_21 :
    b6r4c_00b_odBoxOk 11
      ⟨62, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_22 :
    b6r4c_00b_odBoxOk 11
      ⟨63, 64, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_23 :
    b6r4c_00b_odBoxOk 11
      ⟨64, 65, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_24 :
    b6r4c_00b_odBoxOk 11
      ⟨65, 66, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_25 :
    b6r4c_00b_odBoxOk 11
      ⟨66, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_26 :
    b6r4c_00b_odBoxOk 11
      ⟨67, 68, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_27 :
    b6r4c_00b_odBoxOk 11
      ⟨34, 35, 2, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_28 :
    b6r4c_00b_odBoxOk 11
      ⟨35, 36, 2, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_29 :
    b6r4c_00b_odBoxOk 11
      ⟨36, 37, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_30 :
    b6r4c_00b_odBoxOk 11
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_31 :
    b6r4c_00b_odBoxOk 11
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_32 :
    b6r4c_00b_odBoxOk 11
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_33 :
    b6r4c_00b_odBoxOk 11
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_34 :
    b6r4c_00b_odBoxOk 11
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_35 :
    b6r4c_00b_odBoxOk 11
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_36 :
    b6r4c_00b_odBoxOk 11
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_37 :
    b6r4c_00b_odBoxOk 11
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_38 :
    b6r4c_00b_odBoxOk 11
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_39 :
    b6r4c_00b_odBoxOk 11
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_40 :
    b6r4c_00b_odBoxOk 11
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_41 :
    b6r4c_00b_odBoxOk 11
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_42 :
    b6r4c_00b_odBoxOk 11
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_43 :
    b6r4c_00b_odBoxOk 11
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_44 :
    b6r4c_00b_odBoxOk 11
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_45 :
    b6r4c_00b_odBoxOk 11
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_46 :
    b6r4c_00b_odBoxOk 11
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_47 :
    b6r4c_00b_odBoxOk 11
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_48 :
    b6r4c_00b_odBoxOk 11
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_49 :
    b6r4c_00b_odBoxOk 11
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_50 :
    b6r4c_00b_odBoxOk 11
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_51 :
    b6r4c_00b_odBoxOk 11
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_52 :
    b6r4c_00b_odBoxOk 11
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_53 :
    b6r4c_00b_odBoxOk 11
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_54 :
    b6r4c_00b_odBoxOk 11
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_55 :
    b6r4c_00b_odBoxOk 11
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_56 :
    b6r4c_00b_odBoxOk 11
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_57 :
    b6r4c_00b_odBoxOk 11
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_58 :
    b6r4c_00b_odBoxOk 11
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_59 :
    b6r4c_00b_odBoxOk 11
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_60 :
    b6r4c_00b_odBoxOk 11
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_61 :
    b6r4c_00b_odBoxOk 11
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_62 :
    b6r4c_00b_odBoxOk 11
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_63 :
    b6r4c_00b_odBoxOk 11
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_64 :
    b6r4c_00b_odBoxOk 11
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_65 :
    b6r4c_00b_odBoxOk 11
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_66 :
    b6r4c_00b_odBoxOk 11
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_67 :
    b6r4c_00b_odBoxOk 11
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_68 :
    b6r4c_00b_odBoxOk 11
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od11_69 :
    b6r4c_00b_odBoxOk 11
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r4c_00b_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 11
      48 1 12 1 b6r4c_00b_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od11_69 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_00b_od12_0 :
    b6r4c_00b_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_1 :
    b6r4c_00b_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_2 :
    b6r4c_00b_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_3 :
    b6r4c_00b_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_4 :
    b6r4c_00b_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_5 :
    b6r4c_00b_odBoxOk 12
      ⟨109, 110, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_6 :
    b6r4c_00b_odBoxOk 12
      ⟨110, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_7 :
    b6r4c_00b_odBoxOk 12
      ⟨111, 112, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_8 :
    b6r4c_00b_odBoxOk 12
      ⟨112, 113, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_9 :
    b6r4c_00b_odBoxOk 12
      ⟨113, 114, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_10 :
    b6r4c_00b_odBoxOk 12
      ⟨114, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_11 :
    b6r4c_00b_odBoxOk 12
      ⟨115, 116, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_12 :
    b6r4c_00b_odBoxOk 12
      ⟨116, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_13 :
    b6r4c_00b_odBoxOk 12
      ⟨117, 118, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_14 :
    b6r4c_00b_odBoxOk 12
      ⟨118, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_15 :
    b6r4c_00b_odBoxOk 12
      ⟨119, 120, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_16 :
    b6r4c_00b_odBoxOk 12
      ⟨120, 121, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_17 :
    b6r4c_00b_odBoxOk 12
      ⟨121, 122, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_18 :
    b6r4c_00b_odBoxOk 12
      ⟨122, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_19 :
    b6r4c_00b_odBoxOk 12
      ⟨123, 124, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_20 :
    b6r4c_00b_odBoxOk 12
      ⟨124, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_21 :
    b6r4c_00b_odBoxOk 12
      ⟨125, 126, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_22 :
    b6r4c_00b_odBoxOk 12
      ⟨126, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_23 :
    b6r4c_00b_odBoxOk 12
      ⟨127, 129, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_24 :
    b6r4c_00b_odBoxOk 12
      ⟨129, 131, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_25 :
    b6r4c_00b_odBoxOk 12
      ⟨131, 133, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_26 :
    b6r4c_00b_odBoxOk 12
      ⟨133, 135, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_27 :
    b6r4c_00b_odBoxOk 12
      ⟨135, 137, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_28 :
    b6r4c_00b_odBoxOk 12
      ⟨137, 139, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_29 :
    b6r4c_00b_odBoxOk 12
      ⟨139, 141, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_30 :
    b6r4c_00b_odBoxOk 12
      ⟨141, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_31 :
    b6r4c_00b_odBoxOk 12
      ⟨143, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_32 :
    b6r4c_00b_odBoxOk 12
      ⟨145, 147, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_33 :
    b6r4c_00b_odBoxOk 12
      ⟨147, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_34 :
    b6r4c_00b_odBoxOk 12
      ⟨149, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_35 :
    b6r4c_00b_odBoxOk 12
      ⟨151, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_36 :
    b6r4c_00b_odBoxOk 12
      ⟨153, 155, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_37 :
    b6r4c_00b_odBoxOk 12
      ⟨155, 159, 8, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_38 :
    b6r4c_00b_odBoxOk 12
      ⟨159, 163, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_39 :
    b6r4c_00b_odBoxOk 12
      ⟨163, 167, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_40 :
    b6r4c_00b_odBoxOk 12
      ⟨167, 171, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_41 :
    b6r4c_00b_odBoxOk 12
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_42 :
    b6r4c_00b_odBoxOk 12
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_43 :
    b6r4c_00b_odBoxOk 12
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_44 :
    b6r4c_00b_odBoxOk 12
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_45 :
    b6r4c_00b_odBoxOk 12
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_46 :
    b6r4c_00b_odBoxOk 12
      ⟨191, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_47 :
    b6r4c_00b_odBoxOk 12
      ⟨195, 199, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_48 :
    b6r4c_00b_odBoxOk 12
      ⟨199, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_49 :
    b6r4c_00b_odBoxOk 12
      ⟨203, 207, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_50 :
    b6r4c_00b_odBoxOk 12
      ⟨207, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_51 :
    b6r4c_00b_odBoxOk 12
      ⟨211, 219, 8, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_52 :
    b6r4c_00b_odBoxOk 12
      ⟨219, 227, 8, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_53 :
    b6r4c_00b_odBoxOk 12
      ⟨227, 235, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_54 :
    b6r4c_00b_odBoxOk 12
      ⟨235, 243, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_55 :
    b6r4c_00b_odBoxOk 12
      ⟨243, 251, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_56 :
    b6r4c_00b_odBoxOk 12
      ⟨251, 259, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_57 :
    b6r4c_00b_odBoxOk 12
      ⟨259, 267, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_58 :
    b6r4c_00b_odBoxOk 12
      ⟨267, 275, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_59 :
    b6r4c_00b_odBoxOk 12
      ⟨275, 283, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_60 :
    b6r4c_00b_odBoxOk 12
      ⟨283, 291, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_61 :
    b6r4c_00b_odBoxOk 12
      ⟨291, 299, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_62 :
    b6r4c_00b_odBoxOk 12
      ⟨299, 307, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_63 :
    b6r4c_00b_odBoxOk 12
      ⟨307, 315, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_64 :
    b6r4c_00b_odBoxOk 12
      ⟨315, 323, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_65 :
    b6r4c_00b_odBoxOk 12
      ⟨323, 331, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_66 :
    b6r4c_00b_odBoxOk 12
      ⟨331, 339, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_67 :
    b6r4c_00b_odBoxOk 12
      ⟨339, 355, 8, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_68 :
    b6r4c_00b_odBoxOk 12
      ⟨710, 739, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od12_69 :
    b6r4c_00b_odBoxOk 12
      ⟨739, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r4c_00b_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 12
      48 1 13 1 b6r4c_00b_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od12_69 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
