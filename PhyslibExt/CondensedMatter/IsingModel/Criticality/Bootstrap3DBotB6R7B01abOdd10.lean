/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01abCore

/-!
# Mixed Odd Chunk 10 for `[0.517787,0.517875]x[1.399915,1.39998]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..17]` for `b6r7b_01ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r7b_01ab_od11_0 :
    b6r7b_01ab_odBoxOk 11
      ⟨96, 97, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_1 :
    b6r7b_01ab_odBoxOk 11
      ⟨97, 98, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_2 :
    b6r7b_01ab_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_3 :
    b6r7b_01ab_odBoxOk 11
      ⟨99, 100, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_4 :
    b6r7b_01ab_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_5 :
    b6r7b_01ab_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_6 :
    b6r7b_01ab_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_7 :
    b6r7b_01ab_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_8 :
    b6r7b_01ab_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_9 :
    b6r7b_01ab_odBoxOk 11
      ⟨105, 107, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_10 :
    b6r7b_01ab_odBoxOk 11
      ⟨107, 109, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_11 :
    b6r7b_01ab_odBoxOk 11
      ⟨109, 111, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_12 :
    b6r7b_01ab_odBoxOk 11
      ⟨111, 113, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_13 :
    b6r7b_01ab_odBoxOk 11
      ⟨113, 115, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_14 :
    b6r7b_01ab_odBoxOk 11
      ⟨115, 117, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_15 :
    b6r7b_01ab_odBoxOk 11
      ⟨117, 121, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_16 :
    b6r7b_01ab_odBoxOk 11
      ⟨121, 125, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_17 :
    b6r7b_01ab_odBoxOk 11
      ⟨125, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_18 :
    b6r7b_01ab_odBoxOk 11
      ⟨129, 133, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_19 :
    b6r7b_01ab_odBoxOk 11
      ⟨133, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_20 :
    b6r7b_01ab_odBoxOk 11
      ⟨137, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_21 :
    b6r7b_01ab_odBoxOk 11
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_22 :
    b6r7b_01ab_odBoxOk 11
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_23 :
    b6r7b_01ab_odBoxOk 11
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_24 :
    b6r7b_01ab_odBoxOk 11
      ⟨153, 157, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_25 :
    b6r7b_01ab_odBoxOk 11
      ⟨157, 161, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_26 :
    b6r7b_01ab_odBoxOk 11
      ⟨161, 169, 8, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_27 :
    b6r7b_01ab_odBoxOk 11
      ⟨169, 177, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_28 :
    b6r7b_01ab_odBoxOk 11
      ⟨177, 185, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_29 :
    b6r7b_01ab_odBoxOk 11
      ⟨185, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_30 :
    b6r7b_01ab_odBoxOk 11
      ⟨193, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_31 :
    b6r7b_01ab_odBoxOk 11
      ⟨201, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_32 :
    b6r7b_01ab_odBoxOk 11
      ⟨209, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_33 :
    b6r7b_01ab_odBoxOk 11
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_34 :
    b6r7b_01ab_odBoxOk 11
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_35 :
    b6r7b_01ab_odBoxOk 11
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_36 :
    b6r7b_01ab_odBoxOk 11
      ⟨241, 249, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_37 :
    b6r7b_01ab_odBoxOk 11
      ⟨249, 257, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_38 :
    b6r7b_01ab_odBoxOk 11
      ⟨257, 265, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_39 :
    b6r7b_01ab_odBoxOk 11
      ⟨265, 281, 8, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_40 :
    b6r7b_01ab_odBoxOk 11
      ⟨281, 297, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_41 :
    b6r7b_01ab_odBoxOk 11
      ⟨297, 313, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_42 :
    b6r7b_01ab_odBoxOk 11
      ⟨313, 329, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_43 :
    b6r7b_01ab_odBoxOk 11
      ⟨329, 345, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_44 :
    b6r7b_01ab_odBoxOk 11
      ⟨345, 361, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od11_45 :
    b6r7b_01ab_odBoxOk 11
      ⟨361, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r7b_01ab_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01ab_pPos b6r7b_01ab_pNeg b6r7b_01ab_pPosCol b6r7b_01ab_pNegCol
      207115 207150 559966 559992 400000 11
      48 1 12 1 b6r7b_01ab_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od11_45 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r7b_01ab_od12_0 :
    b6r7b_01ab_odBoxOk 12
      ⟨52, 53, 4, 35, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_1 :
    b6r7b_01ab_odBoxOk 12
      ⟨53, 54, 4, 35, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_2 :
    b6r7b_01ab_odBoxOk 12
      ⟨54, 55, 4, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_3 :
    b6r7b_01ab_odBoxOk 12
      ⟨55, 56, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_4 :
    b6r7b_01ab_odBoxOk 12
      ⟨56, 57, 4, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_5 :
    b6r7b_01ab_odBoxOk 12
      ⟨57, 58, 4, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_6 :
    b6r7b_01ab_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_7 :
    b6r7b_01ab_odBoxOk 12
      ⟨59, 60, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_8 :
    b6r7b_01ab_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_9 :
    b6r7b_01ab_odBoxOk 12
      ⟨61, 62, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_10 :
    b6r7b_01ab_odBoxOk 12
      ⟨62, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_11 :
    b6r7b_01ab_odBoxOk 12
      ⟨63, 64, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_12 :
    b6r7b_01ab_odBoxOk 12
      ⟨64, 65, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_13 :
    b6r7b_01ab_odBoxOk 12
      ⟨65, 66, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_14 :
    b6r7b_01ab_odBoxOk 12
      ⟨33, 34, 2, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_15 :
    b6r7b_01ab_odBoxOk 12
      ⟨34, 35, 2, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_16 :
    b6r7b_01ab_odBoxOk 12
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_17 :
    b6r7b_01ab_odBoxOk 12
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_18 :
    b6r7b_01ab_odBoxOk 12
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_19 :
    b6r7b_01ab_odBoxOk 12
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_20 :
    b6r7b_01ab_odBoxOk 12
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_21 :
    b6r7b_01ab_odBoxOk 12
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_22 :
    b6r7b_01ab_odBoxOk 12
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_23 :
    b6r7b_01ab_odBoxOk 12
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_24 :
    b6r7b_01ab_odBoxOk 12
      ⟨43, 45, 2, 27, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_25 :
    b6r7b_01ab_odBoxOk 12
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_26 :
    b6r7b_01ab_odBoxOk 12
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_27 :
    b6r7b_01ab_odBoxOk 12
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_28 :
    b6r7b_01ab_odBoxOk 12
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_29 :
    b6r7b_01ab_odBoxOk 12
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_30 :
    b6r7b_01ab_odBoxOk 12
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_31 :
    b6r7b_01ab_odBoxOk 12
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_32 :
    b6r7b_01ab_odBoxOk 12
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_33 :
    b6r7b_01ab_odBoxOk 12
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_34 :
    b6r7b_01ab_odBoxOk 12
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_35 :
    b6r7b_01ab_odBoxOk 12
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_36 :
    b6r7b_01ab_odBoxOk 12
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_37 :
    b6r7b_01ab_odBoxOk 12
      ⟨69, 73, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_38 :
    b6r7b_01ab_odBoxOk 12
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_39 :
    b6r7b_01ab_odBoxOk 12
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_40 :
    b6r7b_01ab_odBoxOk 12
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_41 :
    b6r7b_01ab_odBoxOk 12
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_42 :
    b6r7b_01ab_odBoxOk 12
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od12_43 :
    b6r7b_01ab_odBoxOk 12
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r7b_01ab_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01ab_pPos b6r7b_01ab_pNeg b6r7b_01ab_pPosCol b6r7b_01ab_pNegCol
      207115 207150 559966 559992 400000 12
      48 1 13 1 b6r7b_01ab_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od12_43 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r7b_01ab_od13_0 :
    b6r7b_01ab_odBoxOk 13
      ⟨56, 57, 4, 34, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_1 :
    b6r7b_01ab_odBoxOk 13
      ⟨57, 58, 4, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_2 :
    b6r7b_01ab_odBoxOk 13
      ⟨58, 59, 4, 34, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_3 :
    b6r7b_01ab_odBoxOk 13
      ⟨59, 60, 4, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_4 :
    b6r7b_01ab_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_5 :
    b6r7b_01ab_odBoxOk 13
      ⟨61, 62, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_6 :
    b6r7b_01ab_odBoxOk 13
      ⟨62, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_7 :
    b6r7b_01ab_odBoxOk 13
      ⟨63, 64, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_8 :
    b6r7b_01ab_odBoxOk 13
      ⟨64, 65, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_9 :
    b6r7b_01ab_odBoxOk 13
      ⟨65, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_10 :
    b6r7b_01ab_odBoxOk 13
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_11 :
    b6r7b_01ab_odBoxOk 13
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_12 :
    b6r7b_01ab_odBoxOk 13
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_13 :
    b6r7b_01ab_odBoxOk 13
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_14 :
    b6r7b_01ab_odBoxOk 13
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_15 :
    b6r7b_01ab_odBoxOk 13
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_16 :
    b6r7b_01ab_odBoxOk 13
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_17 :
    b6r7b_01ab_odBoxOk 13
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_18 :
    b6r7b_01ab_odBoxOk 13
      ⟨83, 87, 4, 28, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_19 :
    b6r7b_01ab_odBoxOk 13
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_20 :
    b6r7b_01ab_odBoxOk 13
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_21 :
    b6r7b_01ab_odBoxOk 13
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_22 :
    b6r7b_01ab_odBoxOk 13
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_23 :
    b6r7b_01ab_odBoxOk 13
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_24 :
    b6r7b_01ab_odBoxOk 13
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_25 :
    b6r7b_01ab_odBoxOk 13
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_26 :
    b6r7b_01ab_odBoxOk 13
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_27 :
    b6r7b_01ab_odBoxOk 13
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_28 :
    b6r7b_01ab_odBoxOk 13
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_29 :
    b6r7b_01ab_odBoxOk 13
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_30 :
    b6r7b_01ab_odBoxOk 13
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_31 :
    b6r7b_01ab_odBoxOk 13
      ⟨135, 143, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_32 :
    b6r7b_01ab_odBoxOk 13
      ⟨143, 151, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_33 :
    b6r7b_01ab_odBoxOk 13
      ⟨151, 159, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_34 :
    b6r7b_01ab_odBoxOk 13
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_35 :
    b6r7b_01ab_odBoxOk 13
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_36 :
    b6r7b_01ab_odBoxOk 13
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od13_37 :
    b6r7b_01ab_odBoxOk 13
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r7b_01ab_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01ab_pPos b6r7b_01ab_pNeg b6r7b_01ab_pPosCol b6r7b_01ab_pNegCol
      207115 207150 559966 559992 400000 13
      48 1 14 1 b6r7b_01ab_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od13_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r7b_01ab_od14_0 :
    b6r7b_01ab_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_1 :
    b6r7b_01ab_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_2 :
    b6r7b_01ab_odBoxOk 14
      ⟨62, 63, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_3 :
    b6r7b_01ab_odBoxOk 14
      ⟨63, 64, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_4 :
    b6r7b_01ab_odBoxOk 14
      ⟨64, 65, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_5 :
    b6r7b_01ab_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_6 :
    b6r7b_01ab_odBoxOk 14
      ⟨66, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_7 :
    b6r7b_01ab_odBoxOk 14
      ⟨67, 68, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_8 :
    b6r7b_01ab_odBoxOk 14
      ⟨68, 69, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_9 :
    b6r7b_01ab_odBoxOk 14
      ⟨69, 71, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_10 :
    b6r7b_01ab_odBoxOk 14
      ⟨71, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_11 :
    b6r7b_01ab_odBoxOk 14
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_12 :
    b6r7b_01ab_odBoxOk 14
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_13 :
    b6r7b_01ab_odBoxOk 14
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_14 :
    b6r7b_01ab_odBoxOk 14
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_15 :
    b6r7b_01ab_odBoxOk 14
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_16 :
    b6r7b_01ab_odBoxOk 14
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_17 :
    b6r7b_01ab_odBoxOk 14
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_18 :
    b6r7b_01ab_odBoxOk 14
      ⟨87, 91, 4, 27, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_19 :
    b6r7b_01ab_odBoxOk 14
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_20 :
    b6r7b_01ab_odBoxOk 14
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_21 :
    b6r7b_01ab_odBoxOk 14
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_22 :
    b6r7b_01ab_odBoxOk 14
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_23 :
    b6r7b_01ab_odBoxOk 14
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_24 :
    b6r7b_01ab_odBoxOk 14
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_25 :
    b6r7b_01ab_odBoxOk 14
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_26 :
    b6r7b_01ab_odBoxOk 14
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_27 :
    b6r7b_01ab_odBoxOk 14
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_28 :
    b6r7b_01ab_odBoxOk 14
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_29 :
    b6r7b_01ab_odBoxOk 14
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_30 :
    b6r7b_01ab_odBoxOk 14
      ⟨135, 143, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_31 :
    b6r7b_01ab_odBoxOk 14
      ⟨143, 151, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_32 :
    b6r7b_01ab_odBoxOk 14
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_33 :
    b6r7b_01ab_odBoxOk 14
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_34 :
    b6r7b_01ab_odBoxOk 14
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_35 :
    b6r7b_01ab_odBoxOk 14
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od14_36 :
    b6r7b_01ab_odBoxOk 14
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r7b_01ab_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01ab_pPos b6r7b_01ab_pNeg b6r7b_01ab_pPosCol b6r7b_01ab_pNegCol
      207115 207150 559966 559992 400000 14
      48 1 15 1 b6r7b_01ab_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od14_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r7b_01ab_od15_0 :
    b6r7b_01ab_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_1 :
    b6r7b_01ab_odBoxOk 15
      ⟨65, 66, 4, 32, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_2 :
    b6r7b_01ab_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_3 :
    b6r7b_01ab_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_4 :
    b6r7b_01ab_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_5 :
    b6r7b_01ab_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_6 :
    b6r7b_01ab_odBoxOk 15
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_7 :
    b6r7b_01ab_odBoxOk 15
      ⟨71, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_8 :
    b6r7b_01ab_odBoxOk 15
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_9 :
    b6r7b_01ab_odBoxOk 15
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_10 :
    b6r7b_01ab_odBoxOk 15
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_11 :
    b6r7b_01ab_odBoxOk 15
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_12 :
    b6r7b_01ab_odBoxOk 15
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_13 :
    b6r7b_01ab_odBoxOk 15
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_14 :
    b6r7b_01ab_odBoxOk 15
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_15 :
    b6r7b_01ab_odBoxOk 15
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_16 :
    b6r7b_01ab_odBoxOk 15
      ⟨89, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_17 :
    b6r7b_01ab_odBoxOk 15
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_18 :
    b6r7b_01ab_odBoxOk 15
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_19 :
    b6r7b_01ab_odBoxOk 15
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_20 :
    b6r7b_01ab_odBoxOk 15
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_21 :
    b6r7b_01ab_odBoxOk 15
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_22 :
    b6r7b_01ab_odBoxOk 15
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_23 :
    b6r7b_01ab_odBoxOk 15
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_24 :
    b6r7b_01ab_odBoxOk 15
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_25 :
    b6r7b_01ab_odBoxOk 15
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_26 :
    b6r7b_01ab_odBoxOk 15
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_27 :
    b6r7b_01ab_odBoxOk 15
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_28 :
    b6r7b_01ab_odBoxOk 15
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_29 :
    b6r7b_01ab_odBoxOk 15
      ⟨141, 149, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_30 :
    b6r7b_01ab_odBoxOk 15
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_31 :
    b6r7b_01ab_odBoxOk 15
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_32 :
    b6r7b_01ab_odBoxOk 15
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_33 :
    b6r7b_01ab_odBoxOk 15
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od15_34 :
    b6r7b_01ab_odBoxOk 15
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r7b_01ab_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01ab_pPos b6r7b_01ab_pNeg b6r7b_01ab_pPosCol b6r7b_01ab_pNegCol
      207115 207150 559966 559992 400000 15
      48 1 16 1 b6r7b_01ab_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od15_34 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r7b_01ab_od16_0 :
    b6r7b_01ab_odBoxOk 16
      ⟨68, 69, 4, 31, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_1 :
    b6r7b_01ab_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_2 :
    b6r7b_01ab_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_3 :
    b6r7b_01ab_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_4 :
    b6r7b_01ab_odBoxOk 16
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_5 :
    b6r7b_01ab_odBoxOk 16
      ⟨73, 75, 4, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_6 :
    b6r7b_01ab_odBoxOk 16
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_7 :
    b6r7b_01ab_odBoxOk 16
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_8 :
    b6r7b_01ab_odBoxOk 16
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_9 :
    b6r7b_01ab_odBoxOk 16
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_10 :
    b6r7b_01ab_odBoxOk 16
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_11 :
    b6r7b_01ab_odBoxOk 16
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_12 :
    b6r7b_01ab_odBoxOk 16
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_13 :
    b6r7b_01ab_odBoxOk 16
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_14 :
    b6r7b_01ab_odBoxOk 16
      ⟨91, 95, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_15 :
    b6r7b_01ab_odBoxOk 16
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_16 :
    b6r7b_01ab_odBoxOk 16
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_17 :
    b6r7b_01ab_odBoxOk 16
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_18 :
    b6r7b_01ab_odBoxOk 16
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_19 :
    b6r7b_01ab_odBoxOk 16
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_20 :
    b6r7b_01ab_odBoxOk 16
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_21 :
    b6r7b_01ab_odBoxOk 16
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_22 :
    b6r7b_01ab_odBoxOk 16
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_23 :
    b6r7b_01ab_odBoxOk 16
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_24 :
    b6r7b_01ab_odBoxOk 16
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_25 :
    b6r7b_01ab_odBoxOk 16
      ⟨135, 143, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_26 :
    b6r7b_01ab_odBoxOk 16
      ⟨143, 151, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_27 :
    b6r7b_01ab_odBoxOk 16
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_28 :
    b6r7b_01ab_odBoxOk 16
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_29 :
    b6r7b_01ab_odBoxOk 16
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_30 :
    b6r7b_01ab_odBoxOk 16
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od16_31 :
    b6r7b_01ab_odBoxOk 16
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r7b_01ab_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01ab_pPos b6r7b_01ab_pNeg b6r7b_01ab_pPosCol b6r7b_01ab_pNegCol
      207115 207150 559966 559992 400000 16
      48 1 17 1 b6r7b_01ab_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od16_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r7b_01ab_od17_0 :
    b6r7b_01ab_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_1 :
    b6r7b_01ab_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_2 :
    b6r7b_01ab_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_3 :
    b6r7b_01ab_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_4 :
    b6r7b_01ab_odBoxOk 17
      ⟨38, 39, 2, 29, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_5 :
    b6r7b_01ab_odBoxOk 17
      ⟨39, 40, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_6 :
    b6r7b_01ab_odBoxOk 17
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_7 :
    b6r7b_01ab_odBoxOk 17
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_8 :
    b6r7b_01ab_odBoxOk 17
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_9 :
    b6r7b_01ab_odBoxOk 17
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_10 :
    b6r7b_01ab_odBoxOk 17
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_11 :
    b6r7b_01ab_odBoxOk 17
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_12 :
    b6r7b_01ab_odBoxOk 17
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_13 :
    b6r7b_01ab_odBoxOk 17
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_14 :
    b6r7b_01ab_odBoxOk 17
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_15 :
    b6r7b_01ab_odBoxOk 17
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_16 :
    b6r7b_01ab_odBoxOk 17
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_17 :
    b6r7b_01ab_odBoxOk 17
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_18 :
    b6r7b_01ab_odBoxOk 17
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_19 :
    b6r7b_01ab_odBoxOk 17
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_20 :
    b6r7b_01ab_odBoxOk 17
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_21 :
    b6r7b_01ab_odBoxOk 17
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_22 :
    b6r7b_01ab_odBoxOk 17
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_23 :
    b6r7b_01ab_odBoxOk 17
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_24 :
    b6r7b_01ab_odBoxOk 17
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_25 :
    b6r7b_01ab_odBoxOk 17
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_26 :
    b6r7b_01ab_odBoxOk 17
      ⟨73, 77, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_27 :
    b6r7b_01ab_odBoxOk 17
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_28 :
    b6r7b_01ab_odBoxOk 17
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_29 :
    b6r7b_01ab_odBoxOk 17
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_30 :
    b6r7b_01ab_odBoxOk 17
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01ab_od17_31 :
    b6r7b_01ab_odBoxOk 17
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r7b_01ab_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01ab_pPos b6r7b_01ab_pNeg b6r7b_01ab_pPosCol b6r7b_01ab_pNegCol
      207115 207150 559966 559992 400000 17
      48 1 18 1 b6r7b_01ab_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01ab_od17_31 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
