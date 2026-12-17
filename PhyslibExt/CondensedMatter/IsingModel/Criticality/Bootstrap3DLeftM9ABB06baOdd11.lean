/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB06baCore

/-!
# Mixed Odd Chunk 11 for `[0.5165,0.517]x[1.381875,1.382656]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..15]` for `m9abb_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_06ba_od12_0 :
    m9abb_06ba_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_1 :
    m9abb_06ba_odBoxOk 12
      ⟨53, 54, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_2 :
    m9abb_06ba_odBoxOk 12
      ⟨54, 55, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_3 :
    m9abb_06ba_odBoxOk 12
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_4 :
    m9abb_06ba_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_5 :
    m9abb_06ba_odBoxOk 12
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_6 :
    m9abb_06ba_odBoxOk 12
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_7 :
    m9abb_06ba_odBoxOk 12
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_8 :
    m9abb_06ba_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_9 :
    m9abb_06ba_odBoxOk 12
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_10 :
    m9abb_06ba_odBoxOk 12
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_11 :
    m9abb_06ba_odBoxOk 12
      ⟨63, 64, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_12 :
    m9abb_06ba_odBoxOk 12
      ⟨32, 33, 2, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_13 :
    m9abb_06ba_odBoxOk 12
      ⟨33, 34, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_14 :
    m9abb_06ba_odBoxOk 12
      ⟨34, 35, 2, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_15 :
    m9abb_06ba_odBoxOk 12
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_16 :
    m9abb_06ba_odBoxOk 12
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_17 :
    m9abb_06ba_odBoxOk 12
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_18 :
    m9abb_06ba_odBoxOk 12
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_19 :
    m9abb_06ba_odBoxOk 12
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_20 :
    m9abb_06ba_odBoxOk 12
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_21 :
    m9abb_06ba_odBoxOk 12
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_22 :
    m9abb_06ba_odBoxOk 12
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_23 :
    m9abb_06ba_odBoxOk 12
      ⟨43, 45, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_24 :
    m9abb_06ba_odBoxOk 12
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_25 :
    m9abb_06ba_odBoxOk 12
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_26 :
    m9abb_06ba_odBoxOk 12
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_27 :
    m9abb_06ba_odBoxOk 12
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_28 :
    m9abb_06ba_odBoxOk 12
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_29 :
    m9abb_06ba_odBoxOk 12
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_30 :
    m9abb_06ba_odBoxOk 12
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_31 :
    m9abb_06ba_odBoxOk 12
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_32 :
    m9abb_06ba_odBoxOk 12
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_33 :
    m9abb_06ba_odBoxOk 12
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_34 :
    m9abb_06ba_odBoxOk 12
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_35 :
    m9abb_06ba_odBoxOk 12
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_36 :
    m9abb_06ba_odBoxOk 12
      ⟨69, 73, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_37 :
    m9abb_06ba_odBoxOk 12
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_38 :
    m9abb_06ba_odBoxOk 12
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_39 :
    m9abb_06ba_odBoxOk 12
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_40 :
    m9abb_06ba_odBoxOk 12
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_41 :
    m9abb_06ba_odBoxOk 12
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od12_42 :
    m9abb_06ba_odBoxOk 12
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_06ba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06ba_pPos m9abb_06ba_pNeg m9abb_06ba_pPosCol m9abb_06ba_pNegCol
      16528 16544 44220 44245 32000 12
      48 1 13 1 m9abb_06ba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od12_42 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9abb_06ba_od13_0 :
    m9abb_06ba_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_1 :
    m9abb_06ba_odBoxOk 13
      ⟨114, 115, 8, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_2 :
    m9abb_06ba_odBoxOk 13
      ⟨115, 116, 8, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_3 :
    m9abb_06ba_odBoxOk 13
      ⟨116, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_4 :
    m9abb_06ba_odBoxOk 13
      ⟨117, 119, 8, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_5 :
    m9abb_06ba_odBoxOk 13
      ⟨119, 121, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_6 :
    m9abb_06ba_odBoxOk 13
      ⟨121, 123, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_7 :
    m9abb_06ba_odBoxOk 13
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_8 :
    m9abb_06ba_odBoxOk 13
      ⟨125, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_9 :
    m9abb_06ba_odBoxOk 13
      ⟨127, 129, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_10 :
    m9abb_06ba_odBoxOk 13
      ⟨129, 131, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_11 :
    m9abb_06ba_odBoxOk 13
      ⟨131, 133, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_12 :
    m9abb_06ba_odBoxOk 13
      ⟨133, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_13 :
    m9abb_06ba_odBoxOk 13
      ⟨135, 137, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_14 :
    m9abb_06ba_odBoxOk 13
      ⟨137, 141, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_15 :
    m9abb_06ba_odBoxOk 13
      ⟨141, 145, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_16 :
    m9abb_06ba_odBoxOk 13
      ⟨145, 149, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_17 :
    m9abb_06ba_odBoxOk 13
      ⟨149, 153, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_18 :
    m9abb_06ba_odBoxOk 13
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_19 :
    m9abb_06ba_odBoxOk 13
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_20 :
    m9abb_06ba_odBoxOk 13
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_21 :
    m9abb_06ba_odBoxOk 13
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_22 :
    m9abb_06ba_odBoxOk 13
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_23 :
    m9abb_06ba_odBoxOk 13
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_24 :
    m9abb_06ba_odBoxOk 13
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_25 :
    m9abb_06ba_odBoxOk 13
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_26 :
    m9abb_06ba_odBoxOk 13
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_27 :
    m9abb_06ba_odBoxOk 13
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_28 :
    m9abb_06ba_odBoxOk 13
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_29 :
    m9abb_06ba_odBoxOk 13
      ⟨197, 201, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_30 :
    m9abb_06ba_odBoxOk 13
      ⟨201, 209, 8, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_31 :
    m9abb_06ba_odBoxOk 13
      ⟨209, 217, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_32 :
    m9abb_06ba_odBoxOk 13
      ⟨217, 225, 8, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_33 :
    m9abb_06ba_odBoxOk 13
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_34 :
    m9abb_06ba_odBoxOk 13
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_35 :
    m9abb_06ba_odBoxOk 13
      ⟨241, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_36 :
    m9abb_06ba_odBoxOk 13
      ⟨249, 257, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_37 :
    m9abb_06ba_odBoxOk 13
      ⟨257, 265, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_38 :
    m9abb_06ba_odBoxOk 13
      ⟨265, 273, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_39 :
    m9abb_06ba_odBoxOk 13
      ⟨273, 281, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_40 :
    m9abb_06ba_odBoxOk 13
      ⟨281, 289, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_41 :
    m9abb_06ba_odBoxOk 13
      ⟨289, 297, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_42 :
    m9abb_06ba_odBoxOk 13
      ⟨297, 305, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_43 :
    m9abb_06ba_odBoxOk 13
      ⟨305, 313, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_44 :
    m9abb_06ba_odBoxOk 13
      ⟨313, 329, 8, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_45 :
    m9abb_06ba_odBoxOk 13
      ⟨329, 345, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_46 :
    m9abb_06ba_odBoxOk 13
      ⟨345, 361, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_47 :
    m9abb_06ba_odBoxOk 13
      ⟨722, 745, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od13_48 :
    m9abb_06ba_odBoxOk 13
      ⟨745, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_06ba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06ba_pPos m9abb_06ba_pNeg m9abb_06ba_pPosCol m9abb_06ba_pNegCol
      16528 16544 44220 44245 32000 13
      48 1 14 1 m9abb_06ba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od13_48 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9abb_06ba_od14_0 :
    m9abb_06ba_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_1 :
    m9abb_06ba_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_2 :
    m9abb_06ba_odBoxOk 14
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_3 :
    m9abb_06ba_odBoxOk 14
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_4 :
    m9abb_06ba_odBoxOk 14
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_5 :
    m9abb_06ba_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_6 :
    m9abb_06ba_odBoxOk 14
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_7 :
    m9abb_06ba_odBoxOk 14
      ⟨67, 69, 4, 32, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_8 :
    m9abb_06ba_odBoxOk 14
      ⟨69, 71, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_9 :
    m9abb_06ba_odBoxOk 14
      ⟨71, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_10 :
    m9abb_06ba_odBoxOk 14
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_11 :
    m9abb_06ba_odBoxOk 14
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_12 :
    m9abb_06ba_odBoxOk 14
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_13 :
    m9abb_06ba_odBoxOk 14
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_14 :
    m9abb_06ba_odBoxOk 14
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_15 :
    m9abb_06ba_odBoxOk 14
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_16 :
    m9abb_06ba_odBoxOk 14
      ⟨85, 89, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_17 :
    m9abb_06ba_odBoxOk 14
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_18 :
    m9abb_06ba_odBoxOk 14
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_19 :
    m9abb_06ba_odBoxOk 14
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_20 :
    m9abb_06ba_odBoxOk 14
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_21 :
    m9abb_06ba_odBoxOk 14
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_22 :
    m9abb_06ba_odBoxOk 14
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_23 :
    m9abb_06ba_odBoxOk 14
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_24 :
    m9abb_06ba_odBoxOk 14
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_25 :
    m9abb_06ba_odBoxOk 14
      ⟨121, 125, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_26 :
    m9abb_06ba_odBoxOk 14
      ⟨125, 129, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_27 :
    m9abb_06ba_odBoxOk 14
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_28 :
    m9abb_06ba_odBoxOk 14
      ⟨133, 141, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_29 :
    m9abb_06ba_odBoxOk 14
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_30 :
    m9abb_06ba_odBoxOk 14
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_31 :
    m9abb_06ba_odBoxOk 14
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_32 :
    m9abb_06ba_odBoxOk 14
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_33 :
    m9abb_06ba_odBoxOk 14
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od14_34 :
    m9abb_06ba_odBoxOk 14
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_06ba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06ba_pPos m9abb_06ba_pNeg m9abb_06ba_pPosCol m9abb_06ba_pNegCol
      16528 16544 44220 44245 32000 14
      48 1 15 1 m9abb_06ba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od14_34 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9abb_06ba_od15_0 :
    m9abb_06ba_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_1 :
    m9abb_06ba_odBoxOk 15
      ⟨65, 66, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_2 :
    m9abb_06ba_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_3 :
    m9abb_06ba_odBoxOk 15
      ⟨67, 68, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_4 :
    m9abb_06ba_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_5 :
    m9abb_06ba_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_6 :
    m9abb_06ba_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_7 :
    m9abb_06ba_odBoxOk 15
      ⟨71, 72, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_8 :
    m9abb_06ba_odBoxOk 15
      ⟨72, 73, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_9 :
    m9abb_06ba_odBoxOk 15
      ⟨73, 75, 4, 30, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_10 :
    m9abb_06ba_odBoxOk 15
      ⟨75, 77, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_11 :
    m9abb_06ba_odBoxOk 15
      ⟨77, 79, 4, 29, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_12 :
    m9abb_06ba_odBoxOk 15
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_13 :
    m9abb_06ba_odBoxOk 15
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_14 :
    m9abb_06ba_odBoxOk 15
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_15 :
    m9abb_06ba_odBoxOk 15
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_16 :
    m9abb_06ba_odBoxOk 15
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_17 :
    m9abb_06ba_odBoxOk 15
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_18 :
    m9abb_06ba_odBoxOk 15
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_19 :
    m9abb_06ba_odBoxOk 15
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_20 :
    m9abb_06ba_odBoxOk 15
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_21 :
    m9abb_06ba_odBoxOk 15
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_22 :
    m9abb_06ba_odBoxOk 15
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_23 :
    m9abb_06ba_odBoxOk 15
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_24 :
    m9abb_06ba_odBoxOk 15
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_25 :
    m9abb_06ba_odBoxOk 15
      ⟨105, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_26 :
    m9abb_06ba_odBoxOk 15
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_27 :
    m9abb_06ba_odBoxOk 15
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_28 :
    m9abb_06ba_odBoxOk 15
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_29 :
    m9abb_06ba_odBoxOk 15
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_30 :
    m9abb_06ba_odBoxOk 15
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_31 :
    m9abb_06ba_odBoxOk 15
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_32 :
    m9abb_06ba_odBoxOk 15
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_33 :
    m9abb_06ba_odBoxOk 15
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_34 :
    m9abb_06ba_odBoxOk 15
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_35 :
    m9abb_06ba_odBoxOk 15
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_36 :
    m9abb_06ba_odBoxOk 15
      ⟨149, 153, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_37 :
    m9abb_06ba_odBoxOk 15
      ⟨153, 157, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_38 :
    m9abb_06ba_odBoxOk 15
      ⟨157, 161, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_39 :
    m9abb_06ba_odBoxOk 15
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_40 :
    m9abb_06ba_odBoxOk 15
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_41 :
    m9abb_06ba_odBoxOk 15
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_42 :
    m9abb_06ba_odBoxOk 15
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od15_43 :
    m9abb_06ba_odBoxOk 15
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_06ba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06ba_pPos m9abb_06ba_pNeg m9abb_06ba_pPosCol m9abb_06ba_pNegCol
      16528 16544 44220 44245 32000 15
      48 1 16 1 m9abb_06ba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od15_43 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
