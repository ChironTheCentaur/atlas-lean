/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B07aCore

/-!
# Mixed Odd Chunk 11 for `[0.515,0.516]x[1.315,1.3175]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..12]` for `m8b_07a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_07a_od11_0 :
    m8b_07a_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_1 :
    m8b_07a_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_2 :
    m8b_07a_odBoxOk 11
      ⟨98, 99, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_3 :
    m8b_07a_odBoxOk 11
      ⟨99, 100, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_4 :
    m8b_07a_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_5 :
    m8b_07a_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_6 :
    m8b_07a_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_7 :
    m8b_07a_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_8 :
    m8b_07a_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_9 :
    m8b_07a_odBoxOk 11
      ⟨105, 106, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_10 :
    m8b_07a_odBoxOk 11
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_11 :
    m8b_07a_odBoxOk 11
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_12 :
    m8b_07a_odBoxOk 11
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_13 :
    m8b_07a_odBoxOk 11
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_14 :
    m8b_07a_odBoxOk 11
      ⟨55, 56, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_15 :
    m8b_07a_odBoxOk 11
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_16 :
    m8b_07a_odBoxOk 11
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_17 :
    m8b_07a_odBoxOk 11
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_18 :
    m8b_07a_odBoxOk 11
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_19 :
    m8b_07a_odBoxOk 11
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_20 :
    m8b_07a_odBoxOk 11
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_21 :
    m8b_07a_odBoxOk 11
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_22 :
    m8b_07a_odBoxOk 11
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_23 :
    m8b_07a_odBoxOk 11
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_24 :
    m8b_07a_odBoxOk 11
      ⟨65, 67, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_25 :
    m8b_07a_odBoxOk 11
      ⟨67, 69, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_26 :
    m8b_07a_odBoxOk 11
      ⟨69, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_27 :
    m8b_07a_odBoxOk 11
      ⟨71, 73, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_28 :
    m8b_07a_odBoxOk 11
      ⟨73, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_29 :
    m8b_07a_odBoxOk 11
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_30 :
    m8b_07a_odBoxOk 11
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_31 :
    m8b_07a_odBoxOk 11
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_32 :
    m8b_07a_odBoxOk 11
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_33 :
    m8b_07a_odBoxOk 11
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_34 :
    m8b_07a_odBoxOk 11
      ⟨85, 89, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_35 :
    m8b_07a_odBoxOk 11
      ⟨89, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_36 :
    m8b_07a_odBoxOk 11
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_37 :
    m8b_07a_odBoxOk 11
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_38 :
    m8b_07a_odBoxOk 11
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_39 :
    m8b_07a_odBoxOk 11
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_40 :
    m8b_07a_odBoxOk 11
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_41 :
    m8b_07a_odBoxOk 11
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_42 :
    m8b_07a_odBoxOk 11
      ⟨117, 121, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_43 :
    m8b_07a_odBoxOk 11
      ⟨121, 125, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_44 :
    m8b_07a_odBoxOk 11
      ⟨125, 133, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_45 :
    m8b_07a_odBoxOk 11
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_46 :
    m8b_07a_odBoxOk 11
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_47 :
    m8b_07a_odBoxOk 11
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_48 :
    m8b_07a_odBoxOk 11
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_49 :
    m8b_07a_odBoxOk 11
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_50 :
    m8b_07a_odBoxOk 11
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od11_51 :
    m8b_07a_odBoxOk 11
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m8b_07a_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_07a_pPos m8b_07a_pNeg m8b_07a_pPosCol m8b_07a_pNegCol
      1030 1032 2630 2635 2000 11
      48 1 12 1 m8b_07a_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od11_51 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_07a_od12_0 :
    m8b_07a_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_1 :
    m8b_07a_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_2 :
    m8b_07a_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_3 :
    m8b_07a_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_4 :
    m8b_07a_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_5 :
    m8b_07a_odBoxOk 12
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_6 :
    m8b_07a_odBoxOk 12
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_7 :
    m8b_07a_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_8 :
    m8b_07a_odBoxOk 12
      ⟨112, 113, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_9 :
    m8b_07a_odBoxOk 12
      ⟨113, 114, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_10 :
    m8b_07a_odBoxOk 12
      ⟨57, 58, 4, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_11 :
    m8b_07a_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_12 :
    m8b_07a_odBoxOk 12
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_13 :
    m8b_07a_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_14 :
    m8b_07a_odBoxOk 12
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_15 :
    m8b_07a_odBoxOk 12
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_16 :
    m8b_07a_odBoxOk 12
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_17 :
    m8b_07a_odBoxOk 12
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_18 :
    m8b_07a_odBoxOk 12
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_19 :
    m8b_07a_odBoxOk 12
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_20 :
    m8b_07a_odBoxOk 12
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_21 :
    m8b_07a_odBoxOk 12
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_22 :
    m8b_07a_odBoxOk 12
      ⟨69, 70, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_23 :
    m8b_07a_odBoxOk 12
      ⟨70, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_24 :
    m8b_07a_odBoxOk 12
      ⟨71, 72, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_25 :
    m8b_07a_odBoxOk 12
      ⟨72, 73, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_26 :
    m8b_07a_odBoxOk 12
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_27 :
    m8b_07a_odBoxOk 12
      ⟨75, 77, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_28 :
    m8b_07a_odBoxOk 12
      ⟨77, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_29 :
    m8b_07a_odBoxOk 12
      ⟨79, 81, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_30 :
    m8b_07a_odBoxOk 12
      ⟨81, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_31 :
    m8b_07a_odBoxOk 12
      ⟨83, 85, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_32 :
    m8b_07a_odBoxOk 12
      ⟨85, 87, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_33 :
    m8b_07a_odBoxOk 12
      ⟨87, 89, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_34 :
    m8b_07a_odBoxOk 12
      ⟨89, 91, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_35 :
    m8b_07a_odBoxOk 12
      ⟨91, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_36 :
    m8b_07a_odBoxOk 12
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_37 :
    m8b_07a_odBoxOk 12
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_38 :
    m8b_07a_odBoxOk 12
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_39 :
    m8b_07a_odBoxOk 12
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_40 :
    m8b_07a_odBoxOk 12
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_41 :
    m8b_07a_odBoxOk 12
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_42 :
    m8b_07a_odBoxOk 12
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_43 :
    m8b_07a_odBoxOk 12
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_44 :
    m8b_07a_odBoxOk 12
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_45 :
    m8b_07a_odBoxOk 12
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_46 :
    m8b_07a_odBoxOk 12
      ⟨113, 117, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_47 :
    m8b_07a_odBoxOk 12
      ⟨117, 121, 4, 19, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_48 :
    m8b_07a_odBoxOk 12
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_49 :
    m8b_07a_odBoxOk 12
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_50 :
    m8b_07a_odBoxOk 12
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_51 :
    m8b_07a_odBoxOk 12
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_52 :
    m8b_07a_odBoxOk 12
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_53 :
    m8b_07a_odBoxOk 12
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_54 :
    m8b_07a_odBoxOk 12
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_55 :
    m8b_07a_odBoxOk 12
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_56 :
    m8b_07a_odBoxOk 12
      ⟨153, 157, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_57 :
    m8b_07a_odBoxOk 12
      ⟨157, 161, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_58 :
    m8b_07a_odBoxOk 12
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_59 :
    m8b_07a_odBoxOk 12
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_60 :
    m8b_07a_odBoxOk 12
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_61 :
    m8b_07a_odBoxOk 12
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_62 :
    m8b_07a_odBoxOk 12
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_07a_od12_63 :
    m8b_07a_odBoxOk 12
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_07a_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_07a_pPos m8b_07a_pNeg m8b_07a_pPosCol m8b_07a_pNegCol
      1030 1032 2630 2635 2000 12
      48 1 13 1 m8b_07a_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_07a_od12_63 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
