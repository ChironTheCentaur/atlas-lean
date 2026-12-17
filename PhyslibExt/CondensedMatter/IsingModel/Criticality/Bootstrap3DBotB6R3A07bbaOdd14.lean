/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A07bbaCore

/-!
# Mixed Odd Chunk 14 for `[0.517613,0.5177]x[1.39875,1.398875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [21..28]` for `b6r3a_07bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_07bba_od21_0 :
    b6r3a_07bba_odBoxOk 21
      ⟨88, 89, 4, 26, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_1 :
    b6r3a_07bba_odBoxOk 21
      ⟨89, 90, 4, 26, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_2 :
    b6r3a_07bba_odBoxOk 21
      ⟨90, 91, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_3 :
    b6r3a_07bba_odBoxOk 21
      ⟨91, 92, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_4 :
    b6r3a_07bba_odBoxOk 21
      ⟨92, 93, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_5 :
    b6r3a_07bba_odBoxOk 21
      ⟨93, 94, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_6 :
    b6r3a_07bba_odBoxOk 21
      ⟨94, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_7 :
    b6r3a_07bba_odBoxOk 21
      ⟨95, 96, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_8 :
    b6r3a_07bba_odBoxOk 21
      ⟨48, 49, 2, 24, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_9 :
    b6r3a_07bba_odBoxOk 21
      ⟨49, 50, 2, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_10 :
    b6r3a_07bba_odBoxOk 21
      ⟨50, 51, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_11 :
    b6r3a_07bba_odBoxOk 21
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_12 :
    b6r3a_07bba_odBoxOk 21
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_13 :
    b6r3a_07bba_odBoxOk 21
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_14 :
    b6r3a_07bba_odBoxOk 21
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_15 :
    b6r3a_07bba_odBoxOk 21
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_16 :
    b6r3a_07bba_odBoxOk 21
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_17 :
    b6r3a_07bba_odBoxOk 21
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_18 :
    b6r3a_07bba_odBoxOk 21
      ⟨58, 59, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_19 :
    b6r3a_07bba_odBoxOk 21
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_20 :
    b6r3a_07bba_odBoxOk 21
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_21 :
    b6r3a_07bba_odBoxOk 21
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_22 :
    b6r3a_07bba_odBoxOk 21
      ⟨62, 63, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_23 :
    b6r3a_07bba_odBoxOk 21
      ⟨63, 64, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_24 :
    b6r3a_07bba_odBoxOk 21
      ⟨64, 65, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_25 :
    b6r3a_07bba_odBoxOk 21
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_26 :
    b6r3a_07bba_odBoxOk 21
      ⟨66, 67, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_27 :
    b6r3a_07bba_odBoxOk 21
      ⟨67, 68, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_28 :
    b6r3a_07bba_odBoxOk 21
      ⟨68, 69, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_29 :
    b6r3a_07bba_odBoxOk 21
      ⟨69, 70, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_30 :
    b6r3a_07bba_odBoxOk 21
      ⟨70, 71, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_31 :
    b6r3a_07bba_odBoxOk 21
      ⟨71, 72, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_32 :
    b6r3a_07bba_odBoxOk 21
      ⟨72, 73, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_33 :
    b6r3a_07bba_odBoxOk 21
      ⟨73, 74, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_34 :
    b6r3a_07bba_odBoxOk 21
      ⟨74, 75, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_35 :
    b6r3a_07bba_odBoxOk 21
      ⟨75, 76, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_36 :
    b6r3a_07bba_odBoxOk 21
      ⟨76, 77, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_37 :
    b6r3a_07bba_odBoxOk 21
      ⟨77, 78, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_38 :
    b6r3a_07bba_odBoxOk 21
      ⟨78, 79, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_39 :
    b6r3a_07bba_odBoxOk 21
      ⟨79, 80, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_40 :
    b6r3a_07bba_odBoxOk 21
      ⟨80, 81, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_41 :
    b6r3a_07bba_odBoxOk 21
      ⟨81, 82, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_42 :
    b6r3a_07bba_odBoxOk 21
      ⟨41, 42, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_43 :
    b6r3a_07bba_odBoxOk 21
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_44 :
    b6r3a_07bba_odBoxOk 21
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_45 :
    b6r3a_07bba_odBoxOk 21
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_46 :
    b6r3a_07bba_odBoxOk 21
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_47 :
    b6r3a_07bba_odBoxOk 21
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od21_48 :
    b6r3a_07bba_odBoxOk 21
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r3a_07bba_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bba_pPos b6r3a_07bba_pNeg b6r3a_07bba_pPosCol b6r3a_07bba_pNegCol
      41409 41416 111900 111910 80000 21
      48 1 22 1 b6r3a_07bba_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od21_48 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r3a_07bba_od22_0 :
    b6r3a_07bba_odBoxOk 22
      ⟨92, 93, 4, 25, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_1 :
    b6r3a_07bba_odBoxOk 22
      ⟨93, 94, 4, 25, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_2 :
    b6r3a_07bba_odBoxOk 22
      ⟨94, 95, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_3 :
    b6r3a_07bba_odBoxOk 22
      ⟨95, 96, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_4 :
    b6r3a_07bba_odBoxOk 22
      ⟨96, 97, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_5 :
    b6r3a_07bba_odBoxOk 22
      ⟨97, 98, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_6 :
    b6r3a_07bba_odBoxOk 22
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_7 :
    b6r3a_07bba_odBoxOk 22
      ⟨99, 100, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_8 :
    b6r3a_07bba_odBoxOk 22
      ⟨100, 101, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_9 :
    b6r3a_07bba_odBoxOk 22
      ⟨101, 102, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_10 :
    b6r3a_07bba_odBoxOk 22
      ⟨51, 52, 2, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_11 :
    b6r3a_07bba_odBoxOk 22
      ⟨52, 53, 2, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_12 :
    b6r3a_07bba_odBoxOk 22
      ⟨53, 54, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_13 :
    b6r3a_07bba_odBoxOk 22
      ⟨54, 55, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_14 :
    b6r3a_07bba_odBoxOk 22
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_15 :
    b6r3a_07bba_odBoxOk 22
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_16 :
    b6r3a_07bba_odBoxOk 22
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_17 :
    b6r3a_07bba_odBoxOk 22
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_18 :
    b6r3a_07bba_odBoxOk 22
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_19 :
    b6r3a_07bba_odBoxOk 22
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_20 :
    b6r3a_07bba_odBoxOk 22
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_21 :
    b6r3a_07bba_odBoxOk 22
      ⟨62, 63, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_22 :
    b6r3a_07bba_odBoxOk 22
      ⟨63, 65, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_23 :
    b6r3a_07bba_odBoxOk 22
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_24 :
    b6r3a_07bba_odBoxOk 22
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_25 :
    b6r3a_07bba_odBoxOk 22
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_26 :
    b6r3a_07bba_odBoxOk 22
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_27 :
    b6r3a_07bba_odBoxOk 22
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_28 :
    b6r3a_07bba_odBoxOk 22
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_29 :
    b6r3a_07bba_odBoxOk 22
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_30 :
    b6r3a_07bba_odBoxOk 22
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_31 :
    b6r3a_07bba_odBoxOk 22
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_32 :
    b6r3a_07bba_odBoxOk 22
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_33 :
    b6r3a_07bba_odBoxOk 22
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_34 :
    b6r3a_07bba_odBoxOk 22
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_35 :
    b6r3a_07bba_odBoxOk 22
      ⟨89, 93, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od22_36 :
    b6r3a_07bba_odBoxOk 22
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r3a_07bba_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bba_pPos b6r3a_07bba_pNeg b6r3a_07bba_pPosCol b6r3a_07bba_pNegCol
      41409 41416 111900 111910 80000 22
      48 1 23 1 b6r3a_07bba_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od22_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r3a_07bba_od23_0 :
    b6r3a_07bba_odBoxOk 23
      ⟨96, 97, 4, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_1 :
    b6r3a_07bba_odBoxOk 23
      ⟨97, 98, 4, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_2 :
    b6r3a_07bba_odBoxOk 23
      ⟨98, 99, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_3 :
    b6r3a_07bba_odBoxOk 23
      ⟨99, 100, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_4 :
    b6r3a_07bba_odBoxOk 23
      ⟨100, 101, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_5 :
    b6r3a_07bba_odBoxOk 23
      ⟨101, 102, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_6 :
    b6r3a_07bba_odBoxOk 23
      ⟨102, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_7 :
    b6r3a_07bba_odBoxOk 23
      ⟨103, 105, 4, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_8 :
    b6r3a_07bba_odBoxOk 23
      ⟨105, 107, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_9 :
    b6r3a_07bba_odBoxOk 23
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_10 :
    b6r3a_07bba_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_11 :
    b6r3a_07bba_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_12 :
    b6r3a_07bba_odBoxOk 23
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_13 :
    b6r3a_07bba_odBoxOk 23
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_14 :
    b6r3a_07bba_odBoxOk 23
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_15 :
    b6r3a_07bba_odBoxOk 23
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_16 :
    b6r3a_07bba_odBoxOk 23
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_17 :
    b6r3a_07bba_odBoxOk 23
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_18 :
    b6r3a_07bba_odBoxOk 23
      ⟨125, 127, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_19 :
    b6r3a_07bba_odBoxOk 23
      ⟨127, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_20 :
    b6r3a_07bba_odBoxOk 23
      ⟨129, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_21 :
    b6r3a_07bba_odBoxOk 23
      ⟨131, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_22 :
    b6r3a_07bba_odBoxOk 23
      ⟨133, 135, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_23 :
    b6r3a_07bba_odBoxOk 23
      ⟨135, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_24 :
    b6r3a_07bba_odBoxOk 23
      ⟨137, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_25 :
    b6r3a_07bba_odBoxOk 23
      ⟨139, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_26 :
    b6r3a_07bba_odBoxOk 23
      ⟨141, 143, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_27 :
    b6r3a_07bba_odBoxOk 23
      ⟨143, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_28 :
    b6r3a_07bba_odBoxOk 23
      ⟨145, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_29 :
    b6r3a_07bba_odBoxOk 23
      ⟨147, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_30 :
    b6r3a_07bba_odBoxOk 23
      ⟨149, 151, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_31 :
    b6r3a_07bba_odBoxOk 23
      ⟨151, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_32 :
    b6r3a_07bba_odBoxOk 23
      ⟨153, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_33 :
    b6r3a_07bba_odBoxOk 23
      ⟨155, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_34 :
    b6r3a_07bba_odBoxOk 23
      ⟨157, 159, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_35 :
    b6r3a_07bba_odBoxOk 23
      ⟨159, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_36 :
    b6r3a_07bba_odBoxOk 23
      ⟨161, 163, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_37 :
    b6r3a_07bba_odBoxOk 23
      ⟨163, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_38 :
    b6r3a_07bba_odBoxOk 23
      ⟨165, 167, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_39 :
    b6r3a_07bba_odBoxOk 23
      ⟨167, 171, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_40 :
    b6r3a_07bba_odBoxOk 23
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_41 :
    b6r3a_07bba_odBoxOk 23
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_42 :
    b6r3a_07bba_odBoxOk 23
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_43 :
    b6r3a_07bba_odBoxOk 23
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_44 :
    b6r3a_07bba_odBoxOk 23
      ⟨374, 379, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od23_45 :
    b6r3a_07bba_odBoxOk 23
      ⟨379, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r3a_07bba_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bba_pPos b6r3a_07bba_pNeg b6r3a_07bba_pPosCol b6r3a_07bba_pNegCol
      41409 41416 111900 111910 80000 23
      48 1 24 1 b6r3a_07bba_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od23_45 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r3a_07bba_od24_0 :
    b6r3a_07bba_odBoxOk 24
      ⟨100, 101, 4, 23, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_1 :
    b6r3a_07bba_odBoxOk 24
      ⟨101, 102, 4, 23, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_2 :
    b6r3a_07bba_odBoxOk 24
      ⟨102, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_3 :
    b6r3a_07bba_odBoxOk 24
      ⟨103, 104, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_4 :
    b6r3a_07bba_odBoxOk 24
      ⟨104, 105, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_5 :
    b6r3a_07bba_odBoxOk 24
      ⟨105, 106, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_6 :
    b6r3a_07bba_odBoxOk 24
      ⟨53, 54, 2, 22, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_7 :
    b6r3a_07bba_odBoxOk 24
      ⟨54, 55, 2, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_8 :
    b6r3a_07bba_odBoxOk 24
      ⟨55, 56, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_9 :
    b6r3a_07bba_odBoxOk 24
      ⟨56, 57, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_10 :
    b6r3a_07bba_odBoxOk 24
      ⟨57, 58, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_11 :
    b6r3a_07bba_odBoxOk 24
      ⟨58, 59, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_12 :
    b6r3a_07bba_odBoxOk 24
      ⟨59, 60, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_13 :
    b6r3a_07bba_odBoxOk 24
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_14 :
    b6r3a_07bba_odBoxOk 24
      ⟨61, 62, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_15 :
    b6r3a_07bba_odBoxOk 24
      ⟨62, 63, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_16 :
    b6r3a_07bba_odBoxOk 24
      ⟨63, 64, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_17 :
    b6r3a_07bba_odBoxOk 24
      ⟨64, 65, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_18 :
    b6r3a_07bba_odBoxOk 24
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_19 :
    b6r3a_07bba_odBoxOk 24
      ⟨33, 34, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_20 :
    b6r3a_07bba_odBoxOk 24
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_21 :
    b6r3a_07bba_odBoxOk 24
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_22 :
    b6r3a_07bba_odBoxOk 24
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_23 :
    b6r3a_07bba_odBoxOk 24
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_24 :
    b6r3a_07bba_odBoxOk 24
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_25 :
    b6r3a_07bba_odBoxOk 24
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_26 :
    b6r3a_07bba_odBoxOk 24
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_27 :
    b6r3a_07bba_odBoxOk 24
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_28 :
    b6r3a_07bba_odBoxOk 24
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_29 :
    b6r3a_07bba_odBoxOk 24
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_30 :
    b6r3a_07bba_odBoxOk 24
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_31 :
    b6r3a_07bba_odBoxOk 24
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od24_32 :
    b6r3a_07bba_odBoxOk 24
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r3a_07bba_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bba_pPos b6r3a_07bba_pNeg b6r3a_07bba_pPosCol b6r3a_07bba_pNegCol
      41409 41416 111900 111910 80000 24
      48 1 25 1 b6r3a_07bba_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od24_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r3a_07bba_od25_0 :
    b6r3a_07bba_odBoxOk 25
      ⟨104, 105, 4, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_1 :
    b6r3a_07bba_odBoxOk 25
      ⟨105, 106, 4, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_2 :
    b6r3a_07bba_odBoxOk 25
      ⟨106, 107, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_3 :
    b6r3a_07bba_odBoxOk 25
      ⟨107, 108, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_4 :
    b6r3a_07bba_odBoxOk 25
      ⟨108, 109, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_5 :
    b6r3a_07bba_odBoxOk 25
      ⟨109, 111, 4, 21, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_6 :
    b6r3a_07bba_odBoxOk 25
      ⟨111, 113, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_7 :
    b6r3a_07bba_odBoxOk 25
      ⟨113, 115, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_8 :
    b6r3a_07bba_odBoxOk 25
      ⟨115, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_9 :
    b6r3a_07bba_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_10 :
    b6r3a_07bba_odBoxOk 25
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_11 :
    b6r3a_07bba_odBoxOk 25
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_12 :
    b6r3a_07bba_odBoxOk 25
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_13 :
    b6r3a_07bba_odBoxOk 25
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_14 :
    b6r3a_07bba_odBoxOk 25
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_15 :
    b6r3a_07bba_odBoxOk 25
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_16 :
    b6r3a_07bba_odBoxOk 25
      ⟨131, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_17 :
    b6r3a_07bba_odBoxOk 25
      ⟨133, 135, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_18 :
    b6r3a_07bba_odBoxOk 25
      ⟨135, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_19 :
    b6r3a_07bba_odBoxOk 25
      ⟨137, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_20 :
    b6r3a_07bba_odBoxOk 25
      ⟨139, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_21 :
    b6r3a_07bba_odBoxOk 25
      ⟨141, 143, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_22 :
    b6r3a_07bba_odBoxOk 25
      ⟨143, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_23 :
    b6r3a_07bba_odBoxOk 25
      ⟨145, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_24 :
    b6r3a_07bba_odBoxOk 25
      ⟨147, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_25 :
    b6r3a_07bba_odBoxOk 25
      ⟨149, 151, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_26 :
    b6r3a_07bba_odBoxOk 25
      ⟨151, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_27 :
    b6r3a_07bba_odBoxOk 25
      ⟨153, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_28 :
    b6r3a_07bba_odBoxOk 25
      ⟨155, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_29 :
    b6r3a_07bba_odBoxOk 25
      ⟨157, 159, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_30 :
    b6r3a_07bba_odBoxOk 25
      ⟨159, 163, 4, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_31 :
    b6r3a_07bba_odBoxOk 25
      ⟨163, 167, 4, 8, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_32 :
    b6r3a_07bba_odBoxOk 25
      ⟨167, 171, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_33 :
    b6r3a_07bba_odBoxOk 25
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_34 :
    b6r3a_07bba_odBoxOk 25
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_35 :
    b6r3a_07bba_odBoxOk 25
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_36 :
    b6r3a_07bba_odBoxOk 25
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_37 :
    b6r3a_07bba_odBoxOk 25
      ⟨374, 379, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od25_38 :
    b6r3a_07bba_odBoxOk 25
      ⟨379, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r3a_07bba_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bba_pPos b6r3a_07bba_pNeg b6r3a_07bba_pPosCol b6r3a_07bba_pNegCol
      41409 41416 111900 111910 80000 25
      48 1 26 1 b6r3a_07bba_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od25_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r3a_07bba_od26_0 :
    b6r3a_07bba_odBoxOk 26
      ⟨108, 109, 4, 21, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_1 :
    b6r3a_07bba_odBoxOk 26
      ⟨109, 110, 4, 21, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_2 :
    b6r3a_07bba_odBoxOk 26
      ⟨110, 111, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_3 :
    b6r3a_07bba_odBoxOk 26
      ⟨111, 112, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_4 :
    b6r3a_07bba_odBoxOk 26
      ⟨56, 57, 2, 20, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_5 :
    b6r3a_07bba_odBoxOk 26
      ⟨57, 58, 2, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_6 :
    b6r3a_07bba_odBoxOk 26
      ⟨58, 59, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_7 :
    b6r3a_07bba_odBoxOk 26
      ⟨59, 60, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_8 :
    b6r3a_07bba_odBoxOk 26
      ⟨60, 61, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_9 :
    b6r3a_07bba_odBoxOk 26
      ⟨61, 62, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_10 :
    b6r3a_07bba_odBoxOk 26
      ⟨62, 63, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_11 :
    b6r3a_07bba_odBoxOk 26
      ⟨63, 64, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_12 :
    b6r3a_07bba_odBoxOk 26
      ⟨64, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_13 :
    b6r3a_07bba_odBoxOk 26
      ⟨65, 66, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_14 :
    b6r3a_07bba_odBoxOk 26
      ⟨66, 67, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_15 :
    b6r3a_07bba_odBoxOk 26
      ⟨67, 68, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_16 :
    b6r3a_07bba_odBoxOk 26
      ⟨34, 35, 1, 14, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_17 :
    b6r3a_07bba_odBoxOk 26
      ⟨35, 36, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_18 :
    b6r3a_07bba_odBoxOk 26
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_19 :
    b6r3a_07bba_odBoxOk 26
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_20 :
    b6r3a_07bba_odBoxOk 26
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_21 :
    b6r3a_07bba_odBoxOk 26
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_22 :
    b6r3a_07bba_odBoxOk 26
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_23 :
    b6r3a_07bba_odBoxOk 26
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_24 :
    b6r3a_07bba_odBoxOk 26
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_25 :
    b6r3a_07bba_odBoxOk 26
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_26 :
    b6r3a_07bba_odBoxOk 26
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_27 :
    b6r3a_07bba_odBoxOk 26
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od26_28 :
    b6r3a_07bba_odBoxOk 26
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r3a_07bba_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bba_pPos b6r3a_07bba_pNeg b6r3a_07bba_pPosCol b6r3a_07bba_pNegCol
      41409 41416 111900 111910 80000 26
      48 1 27 1 b6r3a_07bba_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od26_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r3a_07bba_od27_0 :
    b6r3a_07bba_odBoxOk 27
      ⟨112, 113, 4, 20, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_1 :
    b6r3a_07bba_odBoxOk 27
      ⟨113, 114, 4, 20, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_2 :
    b6r3a_07bba_odBoxOk 27
      ⟨114, 115, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_3 :
    b6r3a_07bba_odBoxOk 27
      ⟨115, 116, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_4 :
    b6r3a_07bba_odBoxOk 27
      ⟨58, 59, 2, 19, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_5 :
    b6r3a_07bba_odBoxOk 27
      ⟨59, 60, 2, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_6 :
    b6r3a_07bba_odBoxOk 27
      ⟨60, 61, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_7 :
    b6r3a_07bba_odBoxOk 27
      ⟨61, 62, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_8 :
    b6r3a_07bba_odBoxOk 27
      ⟨62, 63, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_9 :
    b6r3a_07bba_odBoxOk 27
      ⟨63, 64, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_10 :
    b6r3a_07bba_odBoxOk 27
      ⟨64, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_11 :
    b6r3a_07bba_odBoxOk 27
      ⟨65, 66, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_12 :
    b6r3a_07bba_odBoxOk 27
      ⟨66, 67, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_13 :
    b6r3a_07bba_odBoxOk 27
      ⟨67, 68, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_14 :
    b6r3a_07bba_odBoxOk 27
      ⟨68, 69, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_15 :
    b6r3a_07bba_odBoxOk 27
      ⟨69, 70, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_16 :
    b6r3a_07bba_odBoxOk 27
      ⟨70, 71, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_17 :
    b6r3a_07bba_odBoxOk 27
      ⟨71, 72, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_18 :
    b6r3a_07bba_odBoxOk 27
      ⟨72, 73, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_19 :
    b6r3a_07bba_odBoxOk 27
      ⟨73, 74, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_20 :
    b6r3a_07bba_odBoxOk 27
      ⟨37, 38, 1, 11, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_21 :
    b6r3a_07bba_odBoxOk 27
      ⟨38, 39, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_22 :
    b6r3a_07bba_odBoxOk 27
      ⟨39, 40, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_23 :
    b6r3a_07bba_odBoxOk 27
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_24 :
    b6r3a_07bba_odBoxOk 27
      ⟨41, 42, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_25 :
    b6r3a_07bba_odBoxOk 27
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_26 :
    b6r3a_07bba_odBoxOk 27
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_27 :
    b6r3a_07bba_odBoxOk 27
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_28 :
    b6r3a_07bba_odBoxOk 27
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_29 :
    b6r3a_07bba_odBoxOk 27
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od27_30 :
    b6r3a_07bba_odBoxOk 27
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r3a_07bba_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bba_pPos b6r3a_07bba_pNeg b6r3a_07bba_pPosCol b6r3a_07bba_pNegCol
      41409 41416 111900 111910 80000 27
      48 1 28 1 b6r3a_07bba_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od27_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r3a_07bba_od28_0 :
    b6r3a_07bba_odBoxOk 28
      ⟨116, 117, 4, 19, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_1 :
    b6r3a_07bba_odBoxOk 28
      ⟨117, 118, 4, 19, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_2 :
    b6r3a_07bba_odBoxOk 28
      ⟨118, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_3 :
    b6r3a_07bba_odBoxOk 28
      ⟨119, 121, 4, 19, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_4 :
    b6r3a_07bba_odBoxOk 28
      ⟨121, 123, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_5 :
    b6r3a_07bba_odBoxOk 28
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_6 :
    b6r3a_07bba_odBoxOk 28
      ⟨125, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_7 :
    b6r3a_07bba_odBoxOk 28
      ⟨127, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_8 :
    b6r3a_07bba_odBoxOk 28
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_9 :
    b6r3a_07bba_odBoxOk 28
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_10 :
    b6r3a_07bba_odBoxOk 28
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_11 :
    b6r3a_07bba_odBoxOk 28
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_12 :
    b6r3a_07bba_odBoxOk 28
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_13 :
    b6r3a_07bba_odBoxOk 28
      ⟨139, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_14 :
    b6r3a_07bba_odBoxOk 28
      ⟨141, 143, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_15 :
    b6r3a_07bba_odBoxOk 28
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_16 :
    b6r3a_07bba_odBoxOk 28
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_17 :
    b6r3a_07bba_odBoxOk 28
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_18 :
    b6r3a_07bba_odBoxOk 28
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_19 :
    b6r3a_07bba_odBoxOk 28
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_20 :
    b6r3a_07bba_odBoxOk 28
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_21 :
    b6r3a_07bba_odBoxOk 28
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_22 :
    b6r3a_07bba_odBoxOk 28
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_23 :
    b6r3a_07bba_odBoxOk 28
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_24 :
    b6r3a_07bba_odBoxOk 28
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_25 :
    b6r3a_07bba_odBoxOk 28
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bba_od28_26 :
    b6r3a_07bba_odBoxOk 28
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r3a_07bba_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bba_pPos b6r3a_07bba_pNeg b6r3a_07bba_pPosCol b6r3a_07bba_pNegCol
      41409 41416 111900 111910 80000 28
      48 1 29 1 b6r3a_07bba_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bba_od28_26 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
