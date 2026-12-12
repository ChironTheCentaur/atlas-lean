/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0204bbabbCore

/-!
# Mixed Odd Chunk 10 for `[0.516875,0.517]x[1.386125,1.38625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..12]` for `m9t02_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_04bbabb_od10_0 :
    m9t02_04bbabb_odBoxOk 10
      ⟨44, 45, 4, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_1 :
    m9t02_04bbabb_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_2 :
    m9t02_04bbabb_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_3 :
    m9t02_04bbabb_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_4 :
    m9t02_04bbabb_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_5 :
    m9t02_04bbabb_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_6 :
    m9t02_04bbabb_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_7 :
    m9t02_04bbabb_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_8 :
    m9t02_04bbabb_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_9 :
    m9t02_04bbabb_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_10 :
    m9t02_04bbabb_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_11 :
    m9t02_04bbabb_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_12 :
    m9t02_04bbabb_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_13 :
    m9t02_04bbabb_odBoxOk 10
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_14 :
    m9t02_04bbabb_odBoxOk 10
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_15 :
    m9t02_04bbabb_odBoxOk 10
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_16 :
    m9t02_04bbabb_odBoxOk 10
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_17 :
    m9t02_04bbabb_odBoxOk 10
      ⟨53, 54, 4, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_18 :
    m9t02_04bbabb_odBoxOk 10
      ⟨54, 55, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_19 :
    m9t02_04bbabb_odBoxOk 10
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_20 :
    m9t02_04bbabb_odBoxOk 10
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_21 :
    m9t02_04bbabb_odBoxOk 10
      ⟨57, 58, 4, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_22 :
    m9t02_04bbabb_odBoxOk 10
      ⟨58, 59, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_23 :
    m9t02_04bbabb_odBoxOk 10
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_24 :
    m9t02_04bbabb_odBoxOk 10
      ⟨60, 61, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_25 :
    m9t02_04bbabb_odBoxOk 10
      ⟨61, 62, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_26 :
    m9t02_04bbabb_odBoxOk 10
      ⟨62, 63, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_27 :
    m9t02_04bbabb_odBoxOk 10
      ⟨63, 64, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_28 :
    m9t02_04bbabb_odBoxOk 10
      ⟨64, 65, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_29 :
    m9t02_04bbabb_odBoxOk 10
      ⟨65, 67, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_30 :
    m9t02_04bbabb_odBoxOk 10
      ⟨67, 69, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_31 :
    m9t02_04bbabb_odBoxOk 10
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_32 :
    m9t02_04bbabb_odBoxOk 10
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_33 :
    m9t02_04bbabb_odBoxOk 10
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_34 :
    m9t02_04bbabb_odBoxOk 10
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_35 :
    m9t02_04bbabb_odBoxOk 10
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_36 :
    m9t02_04bbabb_odBoxOk 10
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_37 :
    m9t02_04bbabb_odBoxOk 10
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_38 :
    m9t02_04bbabb_odBoxOk 10
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_39 :
    m9t02_04bbabb_odBoxOk 10
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_40 :
    m9t02_04bbabb_odBoxOk 10
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_41 :
    m9t02_04bbabb_odBoxOk 10
      ⟨89, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_42 :
    m9t02_04bbabb_odBoxOk 10
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_43 :
    m9t02_04bbabb_odBoxOk 10
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_44 :
    m9t02_04bbabb_odBoxOk 10
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_45 :
    m9t02_04bbabb_odBoxOk 10
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_46 :
    m9t02_04bbabb_odBoxOk 10
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_47 :
    m9t02_04bbabb_odBoxOk 10
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_48 :
    m9t02_04bbabb_odBoxOk 10
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_49 :
    m9t02_04bbabb_odBoxOk 10
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_50 :
    m9t02_04bbabb_odBoxOk 10
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_51 :
    m9t02_04bbabb_odBoxOk 10
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_52 :
    m9t02_04bbabb_odBoxOk 10
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_53 :
    m9t02_04bbabb_odBoxOk 10
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_54 :
    m9t02_04bbabb_odBoxOk 10
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_55 :
    m9t02_04bbabb_odBoxOk 10
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_56 :
    m9t02_04bbabb_odBoxOk 10
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_57 :
    m9t02_04bbabb_odBoxOk 10
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_58 :
    m9t02_04bbabb_odBoxOk 10
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_59 :
    m9t02_04bbabb_odBoxOk 10
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od10_60 :
    m9t02_04bbabb_odBoxOk 10
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_04bbabb_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbabb_pPos m9t02_04bbabb_pNeg m9t02_04bbabb_pPosCol m9t02_04bbabb_pNegCol
      4135 4136 11089 11090 8000 10
      48 1 11 1 m9t02_04bbabb_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od10_60 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_04bbabb_od11_0 :
    m9t02_04bbabb_odBoxOk 11
      ⟨96, 97, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_1 :
    m9t02_04bbabb_odBoxOk 11
      ⟨97, 98, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_2 :
    m9t02_04bbabb_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_3 :
    m9t02_04bbabb_odBoxOk 11
      ⟨99, 100, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_4 :
    m9t02_04bbabb_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_5 :
    m9t02_04bbabb_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_6 :
    m9t02_04bbabb_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_7 :
    m9t02_04bbabb_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_8 :
    m9t02_04bbabb_odBoxOk 11
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_9 :
    m9t02_04bbabb_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_10 :
    m9t02_04bbabb_odBoxOk 11
      ⟨53, 54, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_11 :
    m9t02_04bbabb_odBoxOk 11
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_12 :
    m9t02_04bbabb_odBoxOk 11
      ⟨55, 56, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_13 :
    m9t02_04bbabb_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_14 :
    m9t02_04bbabb_odBoxOk 11
      ⟨57, 58, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_15 :
    m9t02_04bbabb_odBoxOk 11
      ⟨58, 59, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_16 :
    m9t02_04bbabb_odBoxOk 11
      ⟨59, 60, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_17 :
    m9t02_04bbabb_odBoxOk 11
      ⟨30, 31, 2, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_18 :
    m9t02_04bbabb_odBoxOk 11
      ⟨31, 32, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_19 :
    m9t02_04bbabb_odBoxOk 11
      ⟨32, 33, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_20 :
    m9t02_04bbabb_odBoxOk 11
      ⟨33, 34, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_21 :
    m9t02_04bbabb_odBoxOk 11
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_22 :
    m9t02_04bbabb_odBoxOk 11
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_23 :
    m9t02_04bbabb_odBoxOk 11
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_24 :
    m9t02_04bbabb_odBoxOk 11
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_25 :
    m9t02_04bbabb_odBoxOk 11
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_26 :
    m9t02_04bbabb_odBoxOk 11
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_27 :
    m9t02_04bbabb_odBoxOk 11
      ⟨40, 41, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_28 :
    m9t02_04bbabb_odBoxOk 11
      ⟨41, 42, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_29 :
    m9t02_04bbabb_odBoxOk 11
      ⟨21, 22, 1, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_30 :
    m9t02_04bbabb_odBoxOk 11
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_31 :
    m9t02_04bbabb_odBoxOk 11
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_32 :
    m9t02_04bbabb_odBoxOk 11
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_33 :
    m9t02_04bbabb_odBoxOk 11
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_34 :
    m9t02_04bbabb_odBoxOk 11
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_35 :
    m9t02_04bbabb_odBoxOk 11
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_36 :
    m9t02_04bbabb_odBoxOk 11
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_37 :
    m9t02_04bbabb_odBoxOk 11
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_38 :
    m9t02_04bbabb_odBoxOk 11
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_39 :
    m9t02_04bbabb_odBoxOk 11
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_40 :
    m9t02_04bbabb_odBoxOk 11
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_41 :
    m9t02_04bbabb_odBoxOk 11
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_42 :
    m9t02_04bbabb_odBoxOk 11
      ⟨34, 35, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_43 :
    m9t02_04bbabb_odBoxOk 11
      ⟨35, 37, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_44 :
    m9t02_04bbabb_odBoxOk 11
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_45 :
    m9t02_04bbabb_odBoxOk 11
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_46 :
    m9t02_04bbabb_odBoxOk 11
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_47 :
    m9t02_04bbabb_odBoxOk 11
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_48 :
    m9t02_04bbabb_odBoxOk 11
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od11_49 :
    m9t02_04bbabb_odBoxOk 11
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_04bbabb_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbabb_pPos m9t02_04bbabb_pNeg m9t02_04bbabb_pPosCol m9t02_04bbabb_pNegCol
      4135 4136 11089 11090 8000 11
      48 1 12 1 m9t02_04bbabb_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od11_49 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_04bbabb_od12_0 :
    m9t02_04bbabb_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_1 :
    m9t02_04bbabb_odBoxOk 12
      ⟨53, 54, 4, 35, 10, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_2 :
    m9t02_04bbabb_odBoxOk 12
      ⟨54, 55, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_3 :
    m9t02_04bbabb_odBoxOk 12
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_4 :
    m9t02_04bbabb_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_5 :
    m9t02_04bbabb_odBoxOk 12
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_6 :
    m9t02_04bbabb_odBoxOk 12
      ⟨58, 59, 4, 34, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_7 :
    m9t02_04bbabb_odBoxOk 12
      ⟨59, 60, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_8 :
    m9t02_04bbabb_odBoxOk 12
      ⟨60, 61, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_9 :
    m9t02_04bbabb_odBoxOk 12
      ⟨61, 62, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_10 :
    m9t02_04bbabb_odBoxOk 12
      ⟨62, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_11 :
    m9t02_04bbabb_odBoxOk 12
      ⟨63, 64, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_12 :
    m9t02_04bbabb_odBoxOk 12
      ⟨64, 65, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_13 :
    m9t02_04bbabb_odBoxOk 12
      ⟨65, 66, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_14 :
    m9t02_04bbabb_odBoxOk 12
      ⟨33, 34, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_15 :
    m9t02_04bbabb_odBoxOk 12
      ⟨34, 35, 2, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_16 :
    m9t02_04bbabb_odBoxOk 12
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_17 :
    m9t02_04bbabb_odBoxOk 12
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_18 :
    m9t02_04bbabb_odBoxOk 12
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_19 :
    m9t02_04bbabb_odBoxOk 12
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_20 :
    m9t02_04bbabb_odBoxOk 12
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_21 :
    m9t02_04bbabb_odBoxOk 12
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_22 :
    m9t02_04bbabb_odBoxOk 12
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_23 :
    m9t02_04bbabb_odBoxOk 12
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_24 :
    m9t02_04bbabb_odBoxOk 12
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_25 :
    m9t02_04bbabb_odBoxOk 12
      ⟨22, 23, 1, 26, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_26 :
    m9t02_04bbabb_odBoxOk 12
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_27 :
    m9t02_04bbabb_odBoxOk 12
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_28 :
    m9t02_04bbabb_odBoxOk 12
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_29 :
    m9t02_04bbabb_odBoxOk 12
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_30 :
    m9t02_04bbabb_odBoxOk 12
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_31 :
    m9t02_04bbabb_odBoxOk 12
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_32 :
    m9t02_04bbabb_odBoxOk 12
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_33 :
    m9t02_04bbabb_odBoxOk 12
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_34 :
    m9t02_04bbabb_odBoxOk 12
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_35 :
    m9t02_04bbabb_odBoxOk 12
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_36 :
    m9t02_04bbabb_odBoxOk 12
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_37 :
    m9t02_04bbabb_odBoxOk 12
      ⟨34, 35, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_38 :
    m9t02_04bbabb_odBoxOk 12
      ⟨35, 37, 1, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_39 :
    m9t02_04bbabb_odBoxOk 12
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_40 :
    m9t02_04bbabb_odBoxOk 12
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_41 :
    m9t02_04bbabb_odBoxOk 12
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_42 :
    m9t02_04bbabb_odBoxOk 12
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_43 :
    m9t02_04bbabb_odBoxOk 12
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od12_44 :
    m9t02_04bbabb_odBoxOk 12
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_04bbabb_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbabb_pPos m9t02_04bbabb_pNeg m9t02_04bbabb_pPosCol m9t02_04bbabb_pNegCol
      4135 4136 11089 11090 8000 12
      48 1 13 1 m9t02_04bbabb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od12_44 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
