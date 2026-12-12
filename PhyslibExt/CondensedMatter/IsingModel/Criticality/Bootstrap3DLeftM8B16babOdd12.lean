/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16babCore

/-!
# Mixed Odd Chunk 12 for `[0.5165,0.517]x[1.2825,1.28375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [13..15]` for `m8b_16bab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16bab_od13_0 :
    m8b_16bab_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_1 :
    m8b_16bab_odBoxOk 13
      ⟨57, 58, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_2 :
    m8b_16bab_odBoxOk 13
      ⟨116, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_3 :
    m8b_16bab_odBoxOk 13
      ⟨117, 119, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_4 :
    m8b_16bab_odBoxOk 13
      ⟨119, 121, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_5 :
    m8b_16bab_odBoxOk 13
      ⟨121, 123, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_6 :
    m8b_16bab_odBoxOk 13
      ⟨123, 125, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_7 :
    m8b_16bab_odBoxOk 13
      ⟨125, 127, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_8 :
    m8b_16bab_odBoxOk 13
      ⟨127, 129, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_9 :
    m8b_16bab_odBoxOk 13
      ⟨129, 131, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_10 :
    m8b_16bab_odBoxOk 13
      ⟨131, 133, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_11 :
    m8b_16bab_odBoxOk 13
      ⟨133, 135, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_12 :
    m8b_16bab_odBoxOk 13
      ⟨135, 137, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_13 :
    m8b_16bab_odBoxOk 13
      ⟨137, 139, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_14 :
    m8b_16bab_odBoxOk 13
      ⟨139, 141, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_15 :
    m8b_16bab_odBoxOk 13
      ⟨141, 145, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_16 :
    m8b_16bab_odBoxOk 13
      ⟨145, 149, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_17 :
    m8b_16bab_odBoxOk 13
      ⟨149, 153, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_18 :
    m8b_16bab_odBoxOk 13
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_19 :
    m8b_16bab_odBoxOk 13
      ⟨157, 161, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_20 :
    m8b_16bab_odBoxOk 13
      ⟨161, 165, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_21 :
    m8b_16bab_odBoxOk 13
      ⟨165, 169, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_22 :
    m8b_16bab_odBoxOk 13
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_23 :
    m8b_16bab_odBoxOk 13
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_24 :
    m8b_16bab_odBoxOk 13
      ⟨177, 185, 8, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_25 :
    m8b_16bab_odBoxOk 13
      ⟨185, 193, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_26 :
    m8b_16bab_odBoxOk 13
      ⟨193, 201, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_27 :
    m8b_16bab_odBoxOk 13
      ⟨201, 209, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_28 :
    m8b_16bab_odBoxOk 13
      ⟨209, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_29 :
    m8b_16bab_odBoxOk 13
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_30 :
    m8b_16bab_odBoxOk 13
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_31 :
    m8b_16bab_odBoxOk 13
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_32 :
    m8b_16bab_odBoxOk 13
      ⟨241, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_33 :
    m8b_16bab_odBoxOk 13
      ⟨249, 257, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_34 :
    m8b_16bab_odBoxOk 13
      ⟨257, 273, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_35 :
    m8b_16bab_odBoxOk 13
      ⟨273, 289, 8, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_36 :
    m8b_16bab_odBoxOk 13
      ⟨289, 305, 8, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_37 :
    m8b_16bab_odBoxOk 13
      ⟨305, 321, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_38 :
    m8b_16bab_odBoxOk 13
      ⟨321, 337, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_39 :
    m8b_16bab_odBoxOk 13
      ⟨337, 353, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_40 :
    m8b_16bab_odBoxOk 13
      ⟨706, 737, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od13_41 :
    m8b_16bab_odBoxOk 13
      ⟨737, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16bab_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_pPos m8b_16bab_pNeg m8b_16bab_pPosCol m8b_16bab_pNegCol
      2066 2068 5130 5135 4000 13
      48 1 14 1 m8b_16bab_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od13_41 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16bab_od14_0 :
    m8b_16bab_odBoxOk 14
      ⟨120, 121, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_1 :
    m8b_16bab_odBoxOk 14
      ⟨121, 122, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_2 :
    m8b_16bab_odBoxOk 14
      ⟨61, 62, 4, 33, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_3 :
    m8b_16bab_odBoxOk 14
      ⟨62, 63, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_4 :
    m8b_16bab_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_5 :
    m8b_16bab_odBoxOk 14
      ⟨64, 65, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_6 :
    m8b_16bab_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_7 :
    m8b_16bab_odBoxOk 14
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_8 :
    m8b_16bab_odBoxOk 14
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_9 :
    m8b_16bab_odBoxOk 14
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_10 :
    m8b_16bab_odBoxOk 14
      ⟨69, 70, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_11 :
    m8b_16bab_odBoxOk 14
      ⟨70, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_12 :
    m8b_16bab_odBoxOk 14
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_13 :
    m8b_16bab_odBoxOk 14
      ⟨36, 37, 2, 30, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_14 :
    m8b_16bab_odBoxOk 14
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_15 :
    m8b_16bab_odBoxOk 14
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_16 :
    m8b_16bab_odBoxOk 14
      ⟨39, 40, 2, 29, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_17 :
    m8b_16bab_odBoxOk 14
      ⟨40, 41, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_18 :
    m8b_16bab_odBoxOk 14
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_19 :
    m8b_16bab_odBoxOk 14
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_20 :
    m8b_16bab_odBoxOk 14
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_21 :
    m8b_16bab_odBoxOk 14
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_22 :
    m8b_16bab_odBoxOk 14
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_23 :
    m8b_16bab_odBoxOk 14
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_24 :
    m8b_16bab_odBoxOk 14
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_25 :
    m8b_16bab_odBoxOk 14
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_26 :
    m8b_16bab_odBoxOk 14
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_27 :
    m8b_16bab_odBoxOk 14
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_28 :
    m8b_16bab_odBoxOk 14
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_29 :
    m8b_16bab_odBoxOk 14
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_30 :
    m8b_16bab_odBoxOk 14
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_31 :
    m8b_16bab_odBoxOk 14
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_32 :
    m8b_16bab_odBoxOk 14
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_33 :
    m8b_16bab_odBoxOk 14
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_34 :
    m8b_16bab_odBoxOk 14
      ⟨57, 59, 2, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_35 :
    m8b_16bab_odBoxOk 14
      ⟨59, 61, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_36 :
    m8b_16bab_odBoxOk 14
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_37 :
    m8b_16bab_odBoxOk 14
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_38 :
    m8b_16bab_odBoxOk 14
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_39 :
    m8b_16bab_odBoxOk 14
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_40 :
    m8b_16bab_odBoxOk 14
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_41 :
    m8b_16bab_odBoxOk 14
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_42 :
    m8b_16bab_odBoxOk 14
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_43 :
    m8b_16bab_odBoxOk 14
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_44 :
    m8b_16bab_odBoxOk 14
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_45 :
    m8b_16bab_odBoxOk 14
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_46 :
    m8b_16bab_odBoxOk 14
      ⟨81, 83, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_47 :
    m8b_16bab_odBoxOk 14
      ⟨83, 85, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_48 :
    m8b_16bab_odBoxOk 14
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_49 :
    m8b_16bab_odBoxOk 14
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_50 :
    m8b_16bab_odBoxOk 14
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od14_51 :
    m8b_16bab_odBoxOk 14
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16bab_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_pPos m8b_16bab_pNeg m8b_16bab_pPosCol m8b_16bab_pNegCol
      2066 2068 5130 5135 4000 14
      48 1 15 1 m8b_16bab_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od14_51 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16bab_od15_0 :
    m8b_16bab_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_1 :
    m8b_16bab_odBoxOk 15
      ⟨65, 66, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_2 :
    m8b_16bab_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_3 :
    m8b_16bab_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_4 :
    m8b_16bab_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_5 :
    m8b_16bab_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_6 :
    m8b_16bab_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_7 :
    m8b_16bab_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_8 :
    m8b_16bab_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_9 :
    m8b_16bab_odBoxOk 15
      ⟨73, 74, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_10 :
    m8b_16bab_odBoxOk 15
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_11 :
    m8b_16bab_odBoxOk 15
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_12 :
    m8b_16bab_odBoxOk 15
      ⟨38, 39, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_13 :
    m8b_16bab_odBoxOk 15
      ⟨39, 40, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_14 :
    m8b_16bab_odBoxOk 15
      ⟨40, 41, 2, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_15 :
    m8b_16bab_odBoxOk 15
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_16 :
    m8b_16bab_odBoxOk 15
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_17 :
    m8b_16bab_odBoxOk 15
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_18 :
    m8b_16bab_odBoxOk 15
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_19 :
    m8b_16bab_odBoxOk 15
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_20 :
    m8b_16bab_odBoxOk 15
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_21 :
    m8b_16bab_odBoxOk 15
      ⟨47, 49, 2, 25, 12, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_22 :
    m8b_16bab_odBoxOk 15
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_23 :
    m8b_16bab_odBoxOk 15
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_24 :
    m8b_16bab_odBoxOk 15
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_25 :
    m8b_16bab_odBoxOk 15
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_26 :
    m8b_16bab_odBoxOk 15
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_27 :
    m8b_16bab_odBoxOk 15
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_28 :
    m8b_16bab_odBoxOk 15
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_29 :
    m8b_16bab_odBoxOk 15
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_30 :
    m8b_16bab_odBoxOk 15
      ⟨65, 69, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_31 :
    m8b_16bab_odBoxOk 15
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_32 :
    m8b_16bab_odBoxOk 15
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_33 :
    m8b_16bab_odBoxOk 15
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_34 :
    m8b_16bab_odBoxOk 15
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_35 :
    m8b_16bab_odBoxOk 15
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_36 :
    m8b_16bab_odBoxOk 15
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od15_37 :
    m8b_16bab_odBoxOk 15
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16bab_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_pPos m8b_16bab_pNeg m8b_16bab_pPosCol m8b_16bab_pNegCol
      2066 2068 5130 5135 4000 15
      48 1 16 1 m8b_16bab_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od15_37 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
