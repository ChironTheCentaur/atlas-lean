/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA06bbaCore

/-!
# Mixed Odd Chunk 11 for `[0.5165,0.51675]x[1.376406,1.377188]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..14]` for `m9aba_06bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_06bba_od12_0 :
    m9aba_06bba_odBoxOk 12
      ⟨104, 105, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_1 :
    m9aba_06bba_odBoxOk 12
      ⟨105, 106, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_2 :
    m9aba_06bba_odBoxOk 12
      ⟨106, 107, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_3 :
    m9aba_06bba_odBoxOk 12
      ⟨107, 108, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_4 :
    m9aba_06bba_odBoxOk 12
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_5 :
    m9aba_06bba_odBoxOk 12
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_6 :
    m9aba_06bba_odBoxOk 12
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_7 :
    m9aba_06bba_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_8 :
    m9aba_06bba_odBoxOk 12
      ⟨56, 57, 4, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_9 :
    m9aba_06bba_odBoxOk 12
      ⟨57, 58, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_10 :
    m9aba_06bba_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_11 :
    m9aba_06bba_odBoxOk 12
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_12 :
    m9aba_06bba_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_13 :
    m9aba_06bba_odBoxOk 12
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_14 :
    m9aba_06bba_odBoxOk 12
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_15 :
    m9aba_06bba_odBoxOk 12
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_16 :
    m9aba_06bba_odBoxOk 12
      ⟨64, 65, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_17 :
    m9aba_06bba_odBoxOk 12
      ⟨65, 66, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_18 :
    m9aba_06bba_odBoxOk 12
      ⟨66, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_19 :
    m9aba_06bba_odBoxOk 12
      ⟨67, 68, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_20 :
    m9aba_06bba_odBoxOk 12
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_21 :
    m9aba_06bba_odBoxOk 12
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_22 :
    m9aba_06bba_odBoxOk 12
      ⟨36, 37, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_23 :
    m9aba_06bba_odBoxOk 12
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_24 :
    m9aba_06bba_odBoxOk 12
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_25 :
    m9aba_06bba_odBoxOk 12
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_26 :
    m9aba_06bba_odBoxOk 12
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_27 :
    m9aba_06bba_odBoxOk 12
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_28 :
    m9aba_06bba_odBoxOk 12
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_29 :
    m9aba_06bba_odBoxOk 12
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_30 :
    m9aba_06bba_odBoxOk 12
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_31 :
    m9aba_06bba_odBoxOk 12
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_32 :
    m9aba_06bba_odBoxOk 12
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_33 :
    m9aba_06bba_odBoxOk 12
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_34 :
    m9aba_06bba_odBoxOk 12
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_35 :
    m9aba_06bba_odBoxOk 12
      ⟨49, 51, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_36 :
    m9aba_06bba_odBoxOk 12
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_37 :
    m9aba_06bba_odBoxOk 12
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_38 :
    m9aba_06bba_odBoxOk 12
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_39 :
    m9aba_06bba_odBoxOk 12
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_40 :
    m9aba_06bba_odBoxOk 12
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_41 :
    m9aba_06bba_odBoxOk 12
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_42 :
    m9aba_06bba_odBoxOk 12
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_43 :
    m9aba_06bba_odBoxOk 12
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_44 :
    m9aba_06bba_odBoxOk 12
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_45 :
    m9aba_06bba_odBoxOk 12
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_46 :
    m9aba_06bba_odBoxOk 12
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_47 :
    m9aba_06bba_odBoxOk 12
      ⟨73, 75, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_48 :
    m9aba_06bba_odBoxOk 12
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_49 :
    m9aba_06bba_odBoxOk 12
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_50 :
    m9aba_06bba_odBoxOk 12
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_51 :
    m9aba_06bba_odBoxOk 12
      ⟨81, 83, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_52 :
    m9aba_06bba_odBoxOk 12
      ⟨83, 87, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_53 :
    m9aba_06bba_odBoxOk 12
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_54 :
    m9aba_06bba_odBoxOk 12
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od12_55 :
    m9aba_06bba_odBoxOk 12
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9aba_06bba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 12
      48 1 13 1 m9aba_06bba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od12_55 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9aba_06bba_od13_0 :
    m9aba_06bba_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_1 :
    m9aba_06bba_odBoxOk 13
      ⟨114, 115, 8, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_2 :
    m9aba_06bba_odBoxOk 13
      ⟨115, 116, 8, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_3 :
    m9aba_06bba_odBoxOk 13
      ⟨116, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_4 :
    m9aba_06bba_odBoxOk 13
      ⟨117, 118, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_5 :
    m9aba_06bba_odBoxOk 13
      ⟨59, 60, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_6 :
    m9aba_06bba_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_7 :
    m9aba_06bba_odBoxOk 13
      ⟨61, 62, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_8 :
    m9aba_06bba_odBoxOk 13
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_9 :
    m9aba_06bba_odBoxOk 13
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_10 :
    m9aba_06bba_odBoxOk 13
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_11 :
    m9aba_06bba_odBoxOk 13
      ⟨65, 66, 4, 32, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_12 :
    m9aba_06bba_odBoxOk 13
      ⟨66, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_13 :
    m9aba_06bba_odBoxOk 13
      ⟨67, 68, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_14 :
    m9aba_06bba_odBoxOk 13
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_15 :
    m9aba_06bba_odBoxOk 13
      ⟨69, 71, 4, 31, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_16 :
    m9aba_06bba_odBoxOk 13
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_17 :
    m9aba_06bba_odBoxOk 13
      ⟨73, 75, 4, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_18 :
    m9aba_06bba_odBoxOk 13
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_19 :
    m9aba_06bba_odBoxOk 13
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_20 :
    m9aba_06bba_odBoxOk 13
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_21 :
    m9aba_06bba_odBoxOk 13
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_22 :
    m9aba_06bba_odBoxOk 13
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_23 :
    m9aba_06bba_odBoxOk 13
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_24 :
    m9aba_06bba_odBoxOk 13
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_25 :
    m9aba_06bba_odBoxOk 13
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_26 :
    m9aba_06bba_odBoxOk 13
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_27 :
    m9aba_06bba_odBoxOk 13
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_28 :
    m9aba_06bba_odBoxOk 13
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_29 :
    m9aba_06bba_odBoxOk 13
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_30 :
    m9aba_06bba_odBoxOk 13
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_31 :
    m9aba_06bba_odBoxOk 13
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_32 :
    m9aba_06bba_odBoxOk 13
      ⟨103, 107, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_33 :
    m9aba_06bba_odBoxOk 13
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_34 :
    m9aba_06bba_odBoxOk 13
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_35 :
    m9aba_06bba_odBoxOk 13
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_36 :
    m9aba_06bba_odBoxOk 13
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_37 :
    m9aba_06bba_odBoxOk 13
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_38 :
    m9aba_06bba_odBoxOk 13
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_39 :
    m9aba_06bba_odBoxOk 13
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_40 :
    m9aba_06bba_odBoxOk 13
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_41 :
    m9aba_06bba_odBoxOk 13
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_42 :
    m9aba_06bba_odBoxOk 13
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_43 :
    m9aba_06bba_odBoxOk 13
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_44 :
    m9aba_06bba_odBoxOk 13
      ⟨151, 159, 4, 11, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_45 :
    m9aba_06bba_odBoxOk 13
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_46 :
    m9aba_06bba_odBoxOk 13
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_47 :
    m9aba_06bba_odBoxOk 13
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od13_48 :
    m9aba_06bba_odBoxOk 13
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9aba_06bba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 13
      48 1 14 1 m9aba_06bba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od13_48 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9aba_06bba_od14_0 :
    m9aba_06bba_odBoxOk 14
      ⟨60, 61, 4, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_1 :
    m9aba_06bba_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_2 :
    m9aba_06bba_odBoxOk 14
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_3 :
    m9aba_06bba_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_4 :
    m9aba_06bba_odBoxOk 14
      ⟨64, 65, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_5 :
    m9aba_06bba_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_6 :
    m9aba_06bba_odBoxOk 14
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_7 :
    m9aba_06bba_odBoxOk 14
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_8 :
    m9aba_06bba_odBoxOk 14
      ⟨68, 69, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_9 :
    m9aba_06bba_odBoxOk 14
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_10 :
    m9aba_06bba_odBoxOk 14
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_11 :
    m9aba_06bba_odBoxOk 14
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_12 :
    m9aba_06bba_odBoxOk 14
      ⟨73, 75, 4, 30, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_13 :
    m9aba_06bba_odBoxOk 14
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_14 :
    m9aba_06bba_odBoxOk 14
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_15 :
    m9aba_06bba_odBoxOk 14
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_16 :
    m9aba_06bba_odBoxOk 14
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_17 :
    m9aba_06bba_odBoxOk 14
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_18 :
    m9aba_06bba_odBoxOk 14
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_19 :
    m9aba_06bba_odBoxOk 14
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_20 :
    m9aba_06bba_odBoxOk 14
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_21 :
    m9aba_06bba_odBoxOk 14
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_22 :
    m9aba_06bba_odBoxOk 14
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_23 :
    m9aba_06bba_odBoxOk 14
      ⟨95, 99, 4, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_24 :
    m9aba_06bba_odBoxOk 14
      ⟨99, 103, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_25 :
    m9aba_06bba_odBoxOk 14
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_26 :
    m9aba_06bba_odBoxOk 14
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_27 :
    m9aba_06bba_odBoxOk 14
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_28 :
    m9aba_06bba_odBoxOk 14
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_29 :
    m9aba_06bba_odBoxOk 14
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_30 :
    m9aba_06bba_odBoxOk 14
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_31 :
    m9aba_06bba_odBoxOk 14
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_32 :
    m9aba_06bba_odBoxOk 14
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_33 :
    m9aba_06bba_odBoxOk 14
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_34 :
    m9aba_06bba_odBoxOk 14
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_35 :
    m9aba_06bba_odBoxOk 14
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_36 :
    m9aba_06bba_odBoxOk 14
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_37 :
    m9aba_06bba_odBoxOk 14
      ⟨151, 155, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_38 :
    m9aba_06bba_odBoxOk 14
      ⟨155, 159, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_39 :
    m9aba_06bba_odBoxOk 14
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_40 :
    m9aba_06bba_odBoxOk 14
      ⟨163, 171, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_41 :
    m9aba_06bba_odBoxOk 14
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_42 :
    m9aba_06bba_odBoxOk 14
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od14_43 :
    m9aba_06bba_odBoxOk 14
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9aba_06bba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 14
      48 1 15 1 m9aba_06bba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od14_43 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
