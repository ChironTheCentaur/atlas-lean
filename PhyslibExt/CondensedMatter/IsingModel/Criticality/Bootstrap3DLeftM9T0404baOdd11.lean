/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0404baCore

/-!
# Mixed Odd Chunk 11 for `[0.5165,0.51675]x[1.39,1.3905]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..15]` for `m9t04_04ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04_04ba_od12_0 :
    m9t04_04ba_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_1 :
    m9t04_04ba_odBoxOk 12
      ⟨53, 54, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_2 :
    m9t04_04ba_odBoxOk 12
      ⟨54, 55, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_3 :
    m9t04_04ba_odBoxOk 12
      ⟨55, 56, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_4 :
    m9t04_04ba_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_5 :
    m9t04_04ba_odBoxOk 12
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_6 :
    m9t04_04ba_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_7 :
    m9t04_04ba_odBoxOk 12
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_8 :
    m9t04_04ba_odBoxOk 12
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_9 :
    m9t04_04ba_odBoxOk 12
      ⟨61, 62, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_10 :
    m9t04_04ba_odBoxOk 12
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_11 :
    m9t04_04ba_odBoxOk 12
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_12 :
    m9t04_04ba_odBoxOk 12
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_13 :
    m9t04_04ba_odBoxOk 12
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_14 :
    m9t04_04ba_odBoxOk 12
      ⟨66, 67, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_15 :
    m9t04_04ba_odBoxOk 12
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_16 :
    m9t04_04ba_odBoxOk 12
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_17 :
    m9t04_04ba_odBoxOk 12
      ⟨69, 70, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_18 :
    m9t04_04ba_odBoxOk 12
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_19 :
    m9t04_04ba_odBoxOk 12
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_20 :
    m9t04_04ba_odBoxOk 12
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_21 :
    m9t04_04ba_odBoxOk 12
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_22 :
    m9t04_04ba_odBoxOk 12
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_23 :
    m9t04_04ba_odBoxOk 12
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_24 :
    m9t04_04ba_odBoxOk 12
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_25 :
    m9t04_04ba_odBoxOk 12
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_26 :
    m9t04_04ba_odBoxOk 12
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_27 :
    m9t04_04ba_odBoxOk 12
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_28 :
    m9t04_04ba_odBoxOk 12
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_29 :
    m9t04_04ba_odBoxOk 12
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_30 :
    m9t04_04ba_odBoxOk 12
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_31 :
    m9t04_04ba_odBoxOk 12
      ⟨95, 99, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_32 :
    m9t04_04ba_odBoxOk 12
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_33 :
    m9t04_04ba_odBoxOk 12
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_34 :
    m9t04_04ba_odBoxOk 12
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_35 :
    m9t04_04ba_odBoxOk 12
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_36 :
    m9t04_04ba_odBoxOk 12
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_37 :
    m9t04_04ba_odBoxOk 12
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_38 :
    m9t04_04ba_odBoxOk 12
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_39 :
    m9t04_04ba_odBoxOk 12
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_40 :
    m9t04_04ba_odBoxOk 12
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_41 :
    m9t04_04ba_odBoxOk 12
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_42 :
    m9t04_04ba_odBoxOk 12
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_43 :
    m9t04_04ba_odBoxOk 12
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_44 :
    m9t04_04ba_odBoxOk 12
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_45 :
    m9t04_04ba_odBoxOk 12
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_46 :
    m9t04_04ba_odBoxOk 12
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_47 :
    m9t04_04ba_odBoxOk 12
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_48 :
    m9t04_04ba_odBoxOk 12
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od12_49 :
    m9t04_04ba_odBoxOk 12
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t04_04ba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04ba_pPos m9t04_04ba_pNeg m9t04_04ba_pPosCol m9t04_04ba_pNegCol
      2066 2067 5560 5562 4000 12
      48 1 13 1 m9t04_04ba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od12_49 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t04_04ba_od13_0 :
    m9t04_04ba_odBoxOk 13
      ⟨112, 113, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_1 :
    m9t04_04ba_odBoxOk 13
      ⟨113, 115, 8, 34, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_2 :
    m9t04_04ba_odBoxOk 13
      ⟨115, 117, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_3 :
    m9t04_04ba_odBoxOk 13
      ⟨117, 119, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_4 :
    m9t04_04ba_odBoxOk 13
      ⟨119, 121, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_5 :
    m9t04_04ba_odBoxOk 13
      ⟨121, 123, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_6 :
    m9t04_04ba_odBoxOk 13
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_7 :
    m9t04_04ba_odBoxOk 13
      ⟨125, 127, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_8 :
    m9t04_04ba_odBoxOk 13
      ⟨127, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_9 :
    m9t04_04ba_odBoxOk 13
      ⟨129, 133, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_10 :
    m9t04_04ba_odBoxOk 13
      ⟨133, 137, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_11 :
    m9t04_04ba_odBoxOk 13
      ⟨137, 141, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_12 :
    m9t04_04ba_odBoxOk 13
      ⟨141, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_13 :
    m9t04_04ba_odBoxOk 13
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_14 :
    m9t04_04ba_odBoxOk 13
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_15 :
    m9t04_04ba_odBoxOk 13
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_16 :
    m9t04_04ba_odBoxOk 13
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_17 :
    m9t04_04ba_odBoxOk 13
      ⟨161, 169, 8, 28, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_18 :
    m9t04_04ba_odBoxOk 13
      ⟨169, 177, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_19 :
    m9t04_04ba_odBoxOk 13
      ⟨177, 185, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_20 :
    m9t04_04ba_odBoxOk 13
      ⟨185, 193, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_21 :
    m9t04_04ba_odBoxOk 13
      ⟨193, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_22 :
    m9t04_04ba_odBoxOk 13
      ⟨201, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_23 :
    m9t04_04ba_odBoxOk 13
      ⟨209, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_24 :
    m9t04_04ba_odBoxOk 13
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_25 :
    m9t04_04ba_odBoxOk 13
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_26 :
    m9t04_04ba_odBoxOk 13
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_27 :
    m9t04_04ba_odBoxOk 13
      ⟨241, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_28 :
    m9t04_04ba_odBoxOk 13
      ⟨249, 257, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_29 :
    m9t04_04ba_odBoxOk 13
      ⟨257, 265, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_30 :
    m9t04_04ba_odBoxOk 13
      ⟨265, 281, 8, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_31 :
    m9t04_04ba_odBoxOk 13
      ⟨281, 297, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_32 :
    m9t04_04ba_odBoxOk 13
      ⟨297, 313, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_33 :
    m9t04_04ba_odBoxOk 13
      ⟨313, 329, 8, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_34 :
    m9t04_04ba_odBoxOk 13
      ⟨329, 345, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_35 :
    m9t04_04ba_odBoxOk 13
      ⟨345, 361, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od13_36 :
    m9t04_04ba_odBoxOk 13
      ⟨361, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t04_04ba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04ba_pPos m9t04_04ba_pNeg m9t04_04ba_pPosCol m9t04_04ba_pNegCol
      2066 2067 5560 5562 4000 13
      48 1 14 1 m9t04_04ba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od13_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t04_04ba_od14_0 :
    m9t04_04ba_odBoxOk 14
      ⟨60, 61, 4, 33, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_1 :
    m9t04_04ba_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_2 :
    m9t04_04ba_odBoxOk 14
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_3 :
    m9t04_04ba_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_4 :
    m9t04_04ba_odBoxOk 14
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_5 :
    m9t04_04ba_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_6 :
    m9t04_04ba_odBoxOk 14
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_7 :
    m9t04_04ba_odBoxOk 14
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_8 :
    m9t04_04ba_odBoxOk 14
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_9 :
    m9t04_04ba_odBoxOk 14
      ⟨69, 70, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_10 :
    m9t04_04ba_odBoxOk 14
      ⟨70, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_11 :
    m9t04_04ba_odBoxOk 14
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_12 :
    m9t04_04ba_odBoxOk 14
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_13 :
    m9t04_04ba_odBoxOk 14
      ⟨73, 74, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_14 :
    m9t04_04ba_odBoxOk 14
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_15 :
    m9t04_04ba_odBoxOk 14
      ⟨38, 39, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_16 :
    m9t04_04ba_odBoxOk 14
      ⟨39, 40, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_17 :
    m9t04_04ba_odBoxOk 14
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_18 :
    m9t04_04ba_odBoxOk 14
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_19 :
    m9t04_04ba_odBoxOk 14
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_20 :
    m9t04_04ba_odBoxOk 14
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_21 :
    m9t04_04ba_odBoxOk 14
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_22 :
    m9t04_04ba_odBoxOk 14
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_23 :
    m9t04_04ba_odBoxOk 14
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_24 :
    m9t04_04ba_odBoxOk 14
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_25 :
    m9t04_04ba_odBoxOk 14
      ⟨24, 25, 1, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_26 :
    m9t04_04ba_odBoxOk 14
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_27 :
    m9t04_04ba_odBoxOk 14
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_28 :
    m9t04_04ba_odBoxOk 14
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_29 :
    m9t04_04ba_odBoxOk 14
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_30 :
    m9t04_04ba_odBoxOk 14
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_31 :
    m9t04_04ba_odBoxOk 14
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_32 :
    m9t04_04ba_odBoxOk 14
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_33 :
    m9t04_04ba_odBoxOk 14
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_34 :
    m9t04_04ba_odBoxOk 14
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_35 :
    m9t04_04ba_odBoxOk 14
      ⟨34, 35, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_36 :
    m9t04_04ba_odBoxOk 14
      ⟨35, 36, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_37 :
    m9t04_04ba_odBoxOk 14
      ⟨36, 37, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_38 :
    m9t04_04ba_odBoxOk 14
      ⟨37, 38, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_39 :
    m9t04_04ba_odBoxOk 14
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_40 :
    m9t04_04ba_odBoxOk 14
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_41 :
    m9t04_04ba_odBoxOk 14
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_42 :
    m9t04_04ba_odBoxOk 14
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od14_43 :
    m9t04_04ba_odBoxOk 14
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t04_04ba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04ba_pPos m9t04_04ba_pNeg m9t04_04ba_pPosCol m9t04_04ba_pNegCol
      2066 2067 5560 5562 4000 14
      48 1 15 1 m9t04_04ba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od14_43 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t04_04ba_od15_0 :
    m9t04_04ba_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_1 :
    m9t04_04ba_odBoxOk 15
      ⟨65, 66, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_2 :
    m9t04_04ba_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_3 :
    m9t04_04ba_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_4 :
    m9t04_04ba_odBoxOk 15
      ⟨68, 69, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_5 :
    m9t04_04ba_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_6 :
    m9t04_04ba_odBoxOk 15
      ⟨35, 36, 2, 31, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_7 :
    m9t04_04ba_odBoxOk 15
      ⟨36, 37, 2, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_8 :
    m9t04_04ba_odBoxOk 15
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_9 :
    m9t04_04ba_odBoxOk 15
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_10 :
    m9t04_04ba_odBoxOk 15
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_11 :
    m9t04_04ba_odBoxOk 15
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_12 :
    m9t04_04ba_odBoxOk 15
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_13 :
    m9t04_04ba_odBoxOk 15
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_14 :
    m9t04_04ba_odBoxOk 15
      ⟨43, 45, 2, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_15 :
    m9t04_04ba_odBoxOk 15
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_16 :
    m9t04_04ba_odBoxOk 15
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_17 :
    m9t04_04ba_odBoxOk 15
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_18 :
    m9t04_04ba_odBoxOk 15
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_19 :
    m9t04_04ba_odBoxOk 15
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_20 :
    m9t04_04ba_odBoxOk 15
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_21 :
    m9t04_04ba_odBoxOk 15
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_22 :
    m9t04_04ba_odBoxOk 15
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_23 :
    m9t04_04ba_odBoxOk 15
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_24 :
    m9t04_04ba_odBoxOk 15
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_25 :
    m9t04_04ba_odBoxOk 15
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_26 :
    m9t04_04ba_odBoxOk 15
      ⟨67, 71, 2, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_27 :
    m9t04_04ba_odBoxOk 15
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_28 :
    m9t04_04ba_odBoxOk 15
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_29 :
    m9t04_04ba_odBoxOk 15
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_30 :
    m9t04_04ba_odBoxOk 15
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_31 :
    m9t04_04ba_odBoxOk 15
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od15_32 :
    m9t04_04ba_odBoxOk 15
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t04_04ba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04ba_pPos m9t04_04ba_pNeg m9t04_04ba_pPosCol m9t04_04ba_pNegCol
      2066 2067 5560 5562 4000 15
      48 1 16 1 m9t04_04ba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od15_32 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
