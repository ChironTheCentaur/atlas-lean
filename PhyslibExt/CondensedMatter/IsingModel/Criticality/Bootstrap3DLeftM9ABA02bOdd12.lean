/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02bCore

/-!
# Mixed Odd Chunk 12 for `[0.5155,0.516]x[1.375625,1.377188]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [13..15]` for `m9aba_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_02b_od13_0 :
    m9aba_02b_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_1 :
    m9aba_02b_odBoxOk 13
      ⟨114, 115, 8, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_2 :
    m9aba_02b_odBoxOk 13
      ⟨115, 116, 8, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_3 :
    m9aba_02b_odBoxOk 13
      ⟨116, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_4 :
    m9aba_02b_odBoxOk 13
      ⟨117, 118, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_5 :
    m9aba_02b_odBoxOk 13
      ⟨59, 60, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_6 :
    m9aba_02b_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_7 :
    m9aba_02b_odBoxOk 13
      ⟨61, 62, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_8 :
    m9aba_02b_odBoxOk 13
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_9 :
    m9aba_02b_odBoxOk 13
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_10 :
    m9aba_02b_odBoxOk 13
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_11 :
    m9aba_02b_odBoxOk 13
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_12 :
    m9aba_02b_odBoxOk 13
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_13 :
    m9aba_02b_odBoxOk 13
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_14 :
    m9aba_02b_odBoxOk 13
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_15 :
    m9aba_02b_odBoxOk 13
      ⟨69, 71, 4, 31, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_16 :
    m9aba_02b_odBoxOk 13
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_17 :
    m9aba_02b_odBoxOk 13
      ⟨73, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_18 :
    m9aba_02b_odBoxOk 13
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_19 :
    m9aba_02b_odBoxOk 13
      ⟨77, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_20 :
    m9aba_02b_odBoxOk 13
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_21 :
    m9aba_02b_odBoxOk 13
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_22 :
    m9aba_02b_odBoxOk 13
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_23 :
    m9aba_02b_odBoxOk 13
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_24 :
    m9aba_02b_odBoxOk 13
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_25 :
    m9aba_02b_odBoxOk 13
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_26 :
    m9aba_02b_odBoxOk 13
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_27 :
    m9aba_02b_odBoxOk 13
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_28 :
    m9aba_02b_odBoxOk 13
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_29 :
    m9aba_02b_odBoxOk 13
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_30 :
    m9aba_02b_odBoxOk 13
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_31 :
    m9aba_02b_odBoxOk 13
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_32 :
    m9aba_02b_odBoxOk 13
      ⟨103, 107, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_33 :
    m9aba_02b_odBoxOk 13
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_34 :
    m9aba_02b_odBoxOk 13
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_35 :
    m9aba_02b_odBoxOk 13
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_36 :
    m9aba_02b_odBoxOk 13
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_37 :
    m9aba_02b_odBoxOk 13
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_38 :
    m9aba_02b_odBoxOk 13
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_39 :
    m9aba_02b_odBoxOk 13
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_40 :
    m9aba_02b_odBoxOk 13
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_41 :
    m9aba_02b_odBoxOk 13
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_42 :
    m9aba_02b_odBoxOk 13
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_43 :
    m9aba_02b_odBoxOk 13
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_44 :
    m9aba_02b_odBoxOk 13
      ⟨151, 159, 4, 11, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_45 :
    m9aba_02b_odBoxOk 13
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_46 :
    m9aba_02b_odBoxOk 13
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_47 :
    m9aba_02b_odBoxOk 13
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od13_48 :
    m9aba_02b_odBoxOk 13
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9aba_02b_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02b_pPos m9aba_02b_pNeg m9aba_02b_pPosCol m9aba_02b_pNegCol
      8248 8256 22010 22035 16000 13
      48 1 14 1 m9aba_02b_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od13_48 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9aba_02b_od14_0 :
    m9aba_02b_odBoxOk 14
      ⟨60, 61, 4, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_1 :
    m9aba_02b_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_2 :
    m9aba_02b_odBoxOk 14
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_3 :
    m9aba_02b_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_4 :
    m9aba_02b_odBoxOk 14
      ⟨64, 65, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_5 :
    m9aba_02b_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_6 :
    m9aba_02b_odBoxOk 14
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_7 :
    m9aba_02b_odBoxOk 14
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_8 :
    m9aba_02b_odBoxOk 14
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_9 :
    m9aba_02b_odBoxOk 14
      ⟨69, 70, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_10 :
    m9aba_02b_odBoxOk 14
      ⟨70, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_11 :
    m9aba_02b_odBoxOk 14
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_12 :
    m9aba_02b_odBoxOk 14
      ⟨73, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_13 :
    m9aba_02b_odBoxOk 14
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_14 :
    m9aba_02b_odBoxOk 14
      ⟨77, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_15 :
    m9aba_02b_odBoxOk 14
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_16 :
    m9aba_02b_odBoxOk 14
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_17 :
    m9aba_02b_odBoxOk 14
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_18 :
    m9aba_02b_odBoxOk 14
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_19 :
    m9aba_02b_odBoxOk 14
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_20 :
    m9aba_02b_odBoxOk 14
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_21 :
    m9aba_02b_odBoxOk 14
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_22 :
    m9aba_02b_odBoxOk 14
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_23 :
    m9aba_02b_odBoxOk 14
      ⟨95, 99, 4, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_24 :
    m9aba_02b_odBoxOk 14
      ⟨99, 103, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_25 :
    m9aba_02b_odBoxOk 14
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_26 :
    m9aba_02b_odBoxOk 14
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_27 :
    m9aba_02b_odBoxOk 14
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_28 :
    m9aba_02b_odBoxOk 14
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_29 :
    m9aba_02b_odBoxOk 14
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_30 :
    m9aba_02b_odBoxOk 14
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_31 :
    m9aba_02b_odBoxOk 14
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_32 :
    m9aba_02b_odBoxOk 14
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_33 :
    m9aba_02b_odBoxOk 14
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_34 :
    m9aba_02b_odBoxOk 14
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_35 :
    m9aba_02b_odBoxOk 14
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_36 :
    m9aba_02b_odBoxOk 14
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_37 :
    m9aba_02b_odBoxOk 14
      ⟨151, 155, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_38 :
    m9aba_02b_odBoxOk 14
      ⟨155, 159, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_39 :
    m9aba_02b_odBoxOk 14
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_40 :
    m9aba_02b_odBoxOk 14
      ⟨163, 171, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_41 :
    m9aba_02b_odBoxOk 14
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_42 :
    m9aba_02b_odBoxOk 14
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od14_43 :
    m9aba_02b_odBoxOk 14
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9aba_02b_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02b_pPos m9aba_02b_pNeg m9aba_02b_pPosCol m9aba_02b_pNegCol
      8248 8256 22010 22035 16000 14
      48 1 15 1 m9aba_02b_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od14_43 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9aba_02b_od15_0 :
    m9aba_02b_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_1 :
    m9aba_02b_odBoxOk 15
      ⟨65, 66, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_2 :
    m9aba_02b_odBoxOk 15
      ⟨66, 67, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_3 :
    m9aba_02b_odBoxOk 15
      ⟨67, 68, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_4 :
    m9aba_02b_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_5 :
    m9aba_02b_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_6 :
    m9aba_02b_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_7 :
    m9aba_02b_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_8 :
    m9aba_02b_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_9 :
    m9aba_02b_odBoxOk 15
      ⟨73, 74, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_10 :
    m9aba_02b_odBoxOk 15
      ⟨37, 38, 2, 30, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_11 :
    m9aba_02b_odBoxOk 15
      ⟨38, 39, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_12 :
    m9aba_02b_odBoxOk 15
      ⟨39, 40, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_13 :
    m9aba_02b_odBoxOk 15
      ⟨40, 41, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_14 :
    m9aba_02b_odBoxOk 15
      ⟨41, 42, 2, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_15 :
    m9aba_02b_odBoxOk 15
      ⟨42, 43, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_16 :
    m9aba_02b_odBoxOk 15
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_17 :
    m9aba_02b_odBoxOk 15
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_18 :
    m9aba_02b_odBoxOk 15
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_19 :
    m9aba_02b_odBoxOk 15
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_20 :
    m9aba_02b_odBoxOk 15
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_21 :
    m9aba_02b_odBoxOk 15
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_22 :
    m9aba_02b_odBoxOk 15
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_23 :
    m9aba_02b_odBoxOk 15
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_24 :
    m9aba_02b_odBoxOk 15
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_25 :
    m9aba_02b_odBoxOk 15
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_26 :
    m9aba_02b_odBoxOk 15
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_27 :
    m9aba_02b_odBoxOk 15
      ⟨27, 28, 1, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_28 :
    m9aba_02b_odBoxOk 15
      ⟨28, 29, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_29 :
    m9aba_02b_odBoxOk 15
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_30 :
    m9aba_02b_odBoxOk 15
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_31 :
    m9aba_02b_odBoxOk 15
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_32 :
    m9aba_02b_odBoxOk 15
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_33 :
    m9aba_02b_odBoxOk 15
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_34 :
    m9aba_02b_odBoxOk 15
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_35 :
    m9aba_02b_odBoxOk 15
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_36 :
    m9aba_02b_odBoxOk 15
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_37 :
    m9aba_02b_odBoxOk 15
      ⟨37, 38, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_38 :
    m9aba_02b_odBoxOk 15
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_39 :
    m9aba_02b_odBoxOk 15
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_40 :
    m9aba_02b_odBoxOk 15
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_41 :
    m9aba_02b_odBoxOk 15
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_42 :
    m9aba_02b_odBoxOk 15
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02b_od15_43 :
    m9aba_02b_odBoxOk 15
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9aba_02b_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02b_pPos m9aba_02b_pNeg m9aba_02b_pPosCol m9aba_02b_pNegCol
      8248 8256 22010 22035 16000 15
      48 1 16 1 m9aba_02b_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02b_od15_43 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
