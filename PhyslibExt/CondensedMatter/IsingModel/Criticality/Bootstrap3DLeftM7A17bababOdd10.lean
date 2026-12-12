/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A17bababCore

/-!
# Mixed Odd Chunk 10 for `[0.512,0.512375]x[1.289375,1.29]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..26]` for `m7a_17babab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_17babab_od12_0 :
    m7a_17babab_odBoxOk 12
      ⟨52, 53, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_1 :
    m7a_17babab_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_2 :
    m7a_17babab_odBoxOk 12
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_3 :
    m7a_17babab_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_4 :
    m7a_17babab_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_5 :
    m7a_17babab_odBoxOk 12
      ⟨57, 59, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_6 :
    m7a_17babab_odBoxOk 12
      ⟨59, 61, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_7 :
    m7a_17babab_odBoxOk 12
      ⟨61, 63, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_8 :
    m7a_17babab_odBoxOk 12
      ⟨63, 65, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_9 :
    m7a_17babab_odBoxOk 12
      ⟨65, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_10 :
    m7a_17babab_odBoxOk 12
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_11 :
    m7a_17babab_odBoxOk 12
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_12 :
    m7a_17babab_odBoxOk 12
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_13 :
    m7a_17babab_odBoxOk 12
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_14 :
    m7a_17babab_odBoxOk 12
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_15 :
    m7a_17babab_odBoxOk 12
      ⟨77, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_16 :
    m7a_17babab_odBoxOk 12
      ⟨81, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_17 :
    m7a_17babab_odBoxOk 12
      ⟨85, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_18 :
    m7a_17babab_odBoxOk 12
      ⟨89, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_19 :
    m7a_17babab_odBoxOk 12
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_20 :
    m7a_17babab_odBoxOk 12
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_21 :
    m7a_17babab_odBoxOk 12
      ⟨101, 105, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_22 :
    m7a_17babab_odBoxOk 12
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_23 :
    m7a_17babab_odBoxOk 12
      ⟨109, 117, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_24 :
    m7a_17babab_odBoxOk 12
      ⟨117, 125, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_25 :
    m7a_17babab_odBoxOk 12
      ⟨125, 133, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_26 :
    m7a_17babab_odBoxOk 12
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_27 :
    m7a_17babab_odBoxOk 12
      ⟨141, 149, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_28 :
    m7a_17babab_odBoxOk 12
      ⟨149, 157, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_29 :
    m7a_17babab_odBoxOk 12
      ⟨157, 165, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_30 :
    m7a_17babab_odBoxOk 12
      ⟨165, 181, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od12_31 :
    m7a_17babab_odBoxOk 12
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babab_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 12
      48 1 13 1 m7a_17babab_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od12_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_od13_0 :
    m7a_17babab_odBoxOk 13
      ⟨28, 29, 2, 34, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_1 :
    m7a_17babab_odBoxOk 13
      ⟨58, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_2 :
    m7a_17babab_odBoxOk 13
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_3 :
    m7a_17babab_odBoxOk 13
      ⟨30, 31, 2, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_4 :
    m7a_17babab_odBoxOk 13
      ⟨31, 32, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_5 :
    m7a_17babab_odBoxOk 13
      ⟨32, 33, 2, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_6 :
    m7a_17babab_odBoxOk 13
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_7 :
    m7a_17babab_odBoxOk 13
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_8 :
    m7a_17babab_odBoxOk 13
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_9 :
    m7a_17babab_odBoxOk 13
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_10 :
    m7a_17babab_odBoxOk 13
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_11 :
    m7a_17babab_odBoxOk 13
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_12 :
    m7a_17babab_odBoxOk 13
      ⟨39, 41, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_13 :
    m7a_17babab_odBoxOk 13
      ⟨41, 43, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_14 :
    m7a_17babab_odBoxOk 13
      ⟨43, 45, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_15 :
    m7a_17babab_odBoxOk 13
      ⟨45, 47, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_16 :
    m7a_17babab_odBoxOk 13
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_17 :
    m7a_17babab_odBoxOk 13
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_18 :
    m7a_17babab_odBoxOk 13
      ⟨51, 53, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_19 :
    m7a_17babab_odBoxOk 13
      ⟨53, 55, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_20 :
    m7a_17babab_odBoxOk 13
      ⟨55, 59, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_21 :
    m7a_17babab_odBoxOk 13
      ⟨59, 63, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_22 :
    m7a_17babab_odBoxOk 13
      ⟨63, 67, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_23 :
    m7a_17babab_odBoxOk 13
      ⟨67, 71, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_24 :
    m7a_17babab_odBoxOk 13
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_25 :
    m7a_17babab_odBoxOk 13
      ⟨75, 79, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_26 :
    m7a_17babab_odBoxOk 13
      ⟨79, 83, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_27 :
    m7a_17babab_odBoxOk 13
      ⟨83, 87, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_28 :
    m7a_17babab_odBoxOk 13
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od13_29 :
    m7a_17babab_odBoxOk 13
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babab_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 13
      48 1 14 1 m7a_17babab_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od13_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_od14_0 :
    m7a_17babab_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_1 :
    m7a_17babab_odBoxOk 14
      ⟨61, 63, 4, 33, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_2 :
    m7a_17babab_odBoxOk 14
      ⟨63, 65, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_3 :
    m7a_17babab_odBoxOk 14
      ⟨65, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_4 :
    m7a_17babab_odBoxOk 14
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_5 :
    m7a_17babab_odBoxOk 14
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_6 :
    m7a_17babab_odBoxOk 14
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_7 :
    m7a_17babab_odBoxOk 14
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_8 :
    m7a_17babab_odBoxOk 14
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_9 :
    m7a_17babab_odBoxOk 14
      ⟨77, 81, 4, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_10 :
    m7a_17babab_odBoxOk 14
      ⟨81, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_11 :
    m7a_17babab_odBoxOk 14
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_12 :
    m7a_17babab_odBoxOk 14
      ⟨89, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_13 :
    m7a_17babab_odBoxOk 14
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_14 :
    m7a_17babab_odBoxOk 14
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_15 :
    m7a_17babab_odBoxOk 14
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_16 :
    m7a_17babab_odBoxOk 14
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_17 :
    m7a_17babab_odBoxOk 14
      ⟨109, 117, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_18 :
    m7a_17babab_odBoxOk 14
      ⟨117, 125, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_19 :
    m7a_17babab_odBoxOk 14
      ⟨125, 133, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_20 :
    m7a_17babab_odBoxOk 14
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_21 :
    m7a_17babab_odBoxOk 14
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_22 :
    m7a_17babab_odBoxOk 14
      ⟨149, 157, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_23 :
    m7a_17babab_odBoxOk 14
      ⟨157, 165, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_24 :
    m7a_17babab_odBoxOk 14
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_25 :
    m7a_17babab_odBoxOk 14
      ⟨173, 189, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od14_26 :
    m7a_17babab_odBoxOk 14
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babab_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 14
      48 1 15 1 m7a_17babab_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od14_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_od15_0 :
    m7a_17babab_odBoxOk 15
      ⟨32, 33, 2, 32, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_1 :
    m7a_17babab_odBoxOk 15
      ⟨66, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_2 :
    m7a_17babab_odBoxOk 15
      ⟨67, 69, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_3 :
    m7a_17babab_odBoxOk 15
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_4 :
    m7a_17babab_odBoxOk 15
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_5 :
    m7a_17babab_odBoxOk 15
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_6 :
    m7a_17babab_odBoxOk 15
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_7 :
    m7a_17babab_odBoxOk 15
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_8 :
    m7a_17babab_odBoxOk 15
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_9 :
    m7a_17babab_odBoxOk 15
      ⟨81, 85, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_10 :
    m7a_17babab_odBoxOk 15
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_11 :
    m7a_17babab_odBoxOk 15
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_12 :
    m7a_17babab_odBoxOk 15
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_13 :
    m7a_17babab_odBoxOk 15
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_14 :
    m7a_17babab_odBoxOk 15
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_15 :
    m7a_17babab_odBoxOk 15
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_16 :
    m7a_17babab_odBoxOk 15
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_17 :
    m7a_17babab_odBoxOk 15
      ⟨113, 121, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_18 :
    m7a_17babab_odBoxOk 15
      ⟨121, 129, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_19 :
    m7a_17babab_odBoxOk 15
      ⟨129, 137, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_20 :
    m7a_17babab_odBoxOk 15
      ⟨137, 145, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_21 :
    m7a_17babab_odBoxOk 15
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_22 :
    m7a_17babab_odBoxOk 15
      ⟨153, 161, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_23 :
    m7a_17babab_odBoxOk 15
      ⟨161, 169, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_24 :
    m7a_17babab_odBoxOk 15
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od15_25 :
    m7a_17babab_odBoxOk 15
      ⟨177, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babab_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 15
      48 1 16 1 m7a_17babab_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od15_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_od16_0 :
    m7a_17babab_odBoxOk 16
      ⟨34, 35, 2, 31, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_1 :
    m7a_17babab_odBoxOk 16
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_2 :
    m7a_17babab_odBoxOk 16
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_3 :
    m7a_17babab_odBoxOk 16
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_4 :
    m7a_17babab_odBoxOk 16
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_5 :
    m7a_17babab_odBoxOk 16
      ⟨77, 81, 4, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_6 :
    m7a_17babab_odBoxOk 16
      ⟨81, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_7 :
    m7a_17babab_odBoxOk 16
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_8 :
    m7a_17babab_odBoxOk 16
      ⟨89, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_9 :
    m7a_17babab_odBoxOk 16
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_10 :
    m7a_17babab_odBoxOk 16
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_11 :
    m7a_17babab_odBoxOk 16
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_12 :
    m7a_17babab_odBoxOk 16
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_13 :
    m7a_17babab_odBoxOk 16
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_14 :
    m7a_17babab_odBoxOk 16
      ⟨113, 121, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_15 :
    m7a_17babab_odBoxOk 16
      ⟨121, 129, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_16 :
    m7a_17babab_odBoxOk 16
      ⟨129, 137, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_17 :
    m7a_17babab_odBoxOk 16
      ⟨137, 145, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_18 :
    m7a_17babab_odBoxOk 16
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_19 :
    m7a_17babab_odBoxOk 16
      ⟨153, 161, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_20 :
    m7a_17babab_odBoxOk 16
      ⟨161, 169, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_21 :
    m7a_17babab_odBoxOk 16
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od16_22 :
    m7a_17babab_odBoxOk 16
      ⟨177, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babab_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 16
      48 1 17 1 m7a_17babab_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od16_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_od17_0 :
    m7a_17babab_odBoxOk 17
      ⟨36, 37, 2, 30, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_1 :
    m7a_17babab_odBoxOk 17
      ⟨37, 38, 2, 30, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_2 :
    m7a_17babab_odBoxOk 17
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_3 :
    m7a_17babab_odBoxOk 17
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_4 :
    m7a_17babab_odBoxOk 17
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_5 :
    m7a_17babab_odBoxOk 17
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_6 :
    m7a_17babab_odBoxOk 17
      ⟨21, 22, 1, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_7 :
    m7a_17babab_odBoxOk 17
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_8 :
    m7a_17babab_odBoxOk 17
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_9 :
    m7a_17babab_odBoxOk 17
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_10 :
    m7a_17babab_odBoxOk 17
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_11 :
    m7a_17babab_odBoxOk 17
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_12 :
    m7a_17babab_odBoxOk 17
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_13 :
    m7a_17babab_odBoxOk 17
      ⟨28, 29, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_14 :
    m7a_17babab_odBoxOk 17
      ⟨29, 31, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_15 :
    m7a_17babab_odBoxOk 17
      ⟨31, 33, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_16 :
    m7a_17babab_odBoxOk 17
      ⟨33, 35, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_17 :
    m7a_17babab_odBoxOk 17
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_18 :
    m7a_17babab_odBoxOk 17
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_19 :
    m7a_17babab_odBoxOk 17
      ⟨39, 41, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_20 :
    m7a_17babab_odBoxOk 17
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_21 :
    m7a_17babab_odBoxOk 17
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od17_22 :
    m7a_17babab_odBoxOk 17
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babab_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 17
      48 1 18 1 m7a_17babab_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od17_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_od18_0 :
    m7a_17babab_odBoxOk 18
      ⟨38, 39, 2, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od18_1 :
    m7a_17babab_odBoxOk 18
      ⟨39, 40, 2, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od18_2 :
    m7a_17babab_odBoxOk 18
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od18_3 :
    m7a_17babab_odBoxOk 18
      ⟨41, 43, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od18_4 :
    m7a_17babab_odBoxOk 18
      ⟨43, 45, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od18_5 :
    m7a_17babab_odBoxOk 18
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od18_6 :
    m7a_17babab_odBoxOk 18
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od18_7 :
    m7a_17babab_odBoxOk 18
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od18_8 :
    m7a_17babab_odBoxOk 18
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od18_9 :
    m7a_17babab_odBoxOk 18
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od18_10 :
    m7a_17babab_odBoxOk 18
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od18_11 :
    m7a_17babab_odBoxOk 18
      ⟨57, 61, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od18_12 :
    m7a_17babab_odBoxOk 18
      ⟨61, 65, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od18_13 :
    m7a_17babab_odBoxOk 18
      ⟨65, 69, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od18_14 :
    m7a_17babab_odBoxOk 18
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od18_15 :
    m7a_17babab_odBoxOk 18
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od18_16 :
    m7a_17babab_odBoxOk 18
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od18_17 :
    m7a_17babab_odBoxOk 18
      ⟨81, 85, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od18_18 :
    m7a_17babab_odBoxOk 18
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od18_19 :
    m7a_17babab_odBoxOk 18
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babab_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 18
      48 1 19 1 m7a_17babab_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od18_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_od19_0 :
    m7a_17babab_odBoxOk 19
      ⟨40, 41, 2, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od19_1 :
    m7a_17babab_odBoxOk 19
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od19_2 :
    m7a_17babab_odBoxOk 19
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od19_3 :
    m7a_17babab_odBoxOk 19
      ⟨43, 45, 2, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od19_4 :
    m7a_17babab_odBoxOk 19
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od19_5 :
    m7a_17babab_odBoxOk 19
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od19_6 :
    m7a_17babab_odBoxOk 19
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od19_7 :
    m7a_17babab_odBoxOk 19
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od19_8 :
    m7a_17babab_odBoxOk 19
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od19_9 :
    m7a_17babab_odBoxOk 19
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od19_10 :
    m7a_17babab_odBoxOk 19
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od19_11 :
    m7a_17babab_odBoxOk 19
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od19_12 :
    m7a_17babab_odBoxOk 19
      ⟨61, 65, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od19_13 :
    m7a_17babab_odBoxOk 19
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od19_14 :
    m7a_17babab_odBoxOk 19
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od19_15 :
    m7a_17babab_odBoxOk 19
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od19_16 :
    m7a_17babab_odBoxOk 19
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od19_17 :
    m7a_17babab_odBoxOk 19
      ⟨81, 85, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od19_18 :
    m7a_17babab_odBoxOk 19
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od19_19 :
    m7a_17babab_odBoxOk 19
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babab_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 19
      48 1 20 1 m7a_17babab_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od19_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_od20_0 :
    m7a_17babab_odBoxOk 20
      ⟨42, 43, 2, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od20_1 :
    m7a_17babab_odBoxOk 20
      ⟨43, 44, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od20_2 :
    m7a_17babab_odBoxOk 20
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od20_3 :
    m7a_17babab_odBoxOk 20
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od20_4 :
    m7a_17babab_odBoxOk 20
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od20_5 :
    m7a_17babab_odBoxOk 20
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od20_6 :
    m7a_17babab_odBoxOk 20
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od20_7 :
    m7a_17babab_odBoxOk 20
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od20_8 :
    m7a_17babab_odBoxOk 20
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od20_9 :
    m7a_17babab_odBoxOk 20
      ⟨57, 61, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od20_10 :
    m7a_17babab_odBoxOk 20
      ⟨61, 65, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od20_11 :
    m7a_17babab_odBoxOk 20
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od20_12 :
    m7a_17babab_odBoxOk 20
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od20_13 :
    m7a_17babab_odBoxOk 20
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od20_14 :
    m7a_17babab_odBoxOk 20
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od20_15 :
    m7a_17babab_odBoxOk 20
      ⟨81, 85, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od20_16 :
    m7a_17babab_odBoxOk 20
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od20_17 :
    m7a_17babab_odBoxOk 20
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babab_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 20
      48 1 21 1 m7a_17babab_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od20_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_od21_0 :
    m7a_17babab_odBoxOk 21
      ⟨44, 45, 2, 26, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od21_1 :
    m7a_17babab_odBoxOk 21
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od21_2 :
    m7a_17babab_odBoxOk 21
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od21_3 :
    m7a_17babab_odBoxOk 21
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od21_4 :
    m7a_17babab_odBoxOk 21
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od21_5 :
    m7a_17babab_odBoxOk 21
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od21_6 :
    m7a_17babab_odBoxOk 21
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od21_7 :
    m7a_17babab_odBoxOk 21
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od21_8 :
    m7a_17babab_odBoxOk 21
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od21_9 :
    m7a_17babab_odBoxOk 21
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od21_10 :
    m7a_17babab_odBoxOk 21
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od21_11 :
    m7a_17babab_odBoxOk 21
      ⟨63, 67, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od21_12 :
    m7a_17babab_odBoxOk 21
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od21_13 :
    m7a_17babab_odBoxOk 21
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od21_14 :
    m7a_17babab_odBoxOk 21
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od21_15 :
    m7a_17babab_odBoxOk 21
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od21_16 :
    m7a_17babab_odBoxOk 21
      ⟨83, 87, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od21_17 :
    m7a_17babab_odBoxOk 21
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od21_18 :
    m7a_17babab_odBoxOk 21
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babab_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 21
      48 1 22 1 m7a_17babab_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od21_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_od22_0 :
    m7a_17babab_odBoxOk 22
      ⟨46, 47, 2, 25, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od22_1 :
    m7a_17babab_odBoxOk 22
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od22_2 :
    m7a_17babab_odBoxOk 22
      ⟨24, 25, 1, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od22_3 :
    m7a_17babab_odBoxOk 22
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od22_4 :
    m7a_17babab_odBoxOk 22
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od22_5 :
    m7a_17babab_odBoxOk 22
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od22_6 :
    m7a_17babab_odBoxOk 22
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od22_7 :
    m7a_17babab_odBoxOk 22
      ⟨29, 31, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od22_8 :
    m7a_17babab_odBoxOk 22
      ⟨31, 33, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od22_9 :
    m7a_17babab_odBoxOk 22
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od22_10 :
    m7a_17babab_odBoxOk 22
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od22_11 :
    m7a_17babab_odBoxOk 22
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od22_12 :
    m7a_17babab_odBoxOk 22
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od22_13 :
    m7a_17babab_odBoxOk 22
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od22_14 :
    m7a_17babab_odBoxOk 22
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od22_15 :
    m7a_17babab_odBoxOk 22
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babab_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 22
      48 1 23 1 m7a_17babab_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od22_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_od23_0 :
    m7a_17babab_odBoxOk 23
      ⟨48, 49, 2, 24, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od23_1 :
    m7a_17babab_odBoxOk 23
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od23_2 :
    m7a_17babab_odBoxOk 23
      ⟨25, 26, 1, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od23_3 :
    m7a_17babab_odBoxOk 23
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od23_4 :
    m7a_17babab_odBoxOk 23
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od23_5 :
    m7a_17babab_odBoxOk 23
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od23_6 :
    m7a_17babab_odBoxOk 23
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od23_7 :
    m7a_17babab_odBoxOk 23
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od23_8 :
    m7a_17babab_odBoxOk 23
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od23_9 :
    m7a_17babab_odBoxOk 23
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od23_10 :
    m7a_17babab_odBoxOk 23
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od23_11 :
    m7a_17babab_odBoxOk 23
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od23_12 :
    m7a_17babab_odBoxOk 23
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od23_13 :
    m7a_17babab_odBoxOk 23
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od23_14 :
    m7a_17babab_odBoxOk 23
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od23_15 :
    m7a_17babab_odBoxOk 23
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od23_16 :
    m7a_17babab_odBoxOk 23
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babab_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 23
      48 1 24 1 m7a_17babab_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od23_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_od24_0 :
    m7a_17babab_odBoxOk 24
      ⟨50, 51, 2, 23, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od24_1 :
    m7a_17babab_odBoxOk 24
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od24_2 :
    m7a_17babab_odBoxOk 24
      ⟨26, 27, 1, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od24_3 :
    m7a_17babab_odBoxOk 24
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od24_4 :
    m7a_17babab_odBoxOk 24
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od24_5 :
    m7a_17babab_odBoxOk 24
      ⟨29, 31, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od24_6 :
    m7a_17babab_odBoxOk 24
      ⟨31, 33, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od24_7 :
    m7a_17babab_odBoxOk 24
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od24_8 :
    m7a_17babab_odBoxOk 24
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od24_9 :
    m7a_17babab_odBoxOk 24
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od24_10 :
    m7a_17babab_odBoxOk 24
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od24_11 :
    m7a_17babab_odBoxOk 24
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od24_12 :
    m7a_17babab_odBoxOk 24
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od24_13 :
    m7a_17babab_odBoxOk 24
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babab_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 24
      48 1 25 1 m7a_17babab_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od24_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_od25_0 :
    m7a_17babab_odBoxOk 25
      ⟨52, 53, 2, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od25_1 :
    m7a_17babab_odBoxOk 25
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od25_2 :
    m7a_17babab_odBoxOk 25
      ⟨27, 28, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od25_3 :
    m7a_17babab_odBoxOk 25
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od25_4 :
    m7a_17babab_odBoxOk 25
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od25_5 :
    m7a_17babab_odBoxOk 25
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od25_6 :
    m7a_17babab_odBoxOk 25
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od25_7 :
    m7a_17babab_odBoxOk 25
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od25_8 :
    m7a_17babab_odBoxOk 25
      ⟨33, 35, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od25_9 :
    m7a_17babab_odBoxOk 25
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od25_10 :
    m7a_17babab_odBoxOk 25
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od25_11 :
    m7a_17babab_odBoxOk 25
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od25_12 :
    m7a_17babab_odBoxOk 25
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od25_13 :
    m7a_17babab_odBoxOk 25
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od25_14 :
    m7a_17babab_odBoxOk 25
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babab_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 25
      48 1 26 1 m7a_17babab_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od25_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_od26_0 :
    m7a_17babab_odBoxOk 26
      ⟨54, 55, 2, 21, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od26_1 :
    m7a_17babab_odBoxOk 26
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od26_2 :
    m7a_17babab_odBoxOk 26
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od26_3 :
    m7a_17babab_odBoxOk 26
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od26_4 :
    m7a_17babab_odBoxOk 26
      ⟨30, 32, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od26_5 :
    m7a_17babab_odBoxOk 26
      ⟨32, 34, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od26_6 :
    m7a_17babab_odBoxOk 26
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od26_7 :
    m7a_17babab_odBoxOk 26
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od26_8 :
    m7a_17babab_odBoxOk 26
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od26_9 :
    m7a_17babab_odBoxOk 26
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od26_10 :
    m7a_17babab_odBoxOk 26
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od26_11 :
    m7a_17babab_odBoxOk 26
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od26_12 :
    m7a_17babab_odBoxOk 26
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babab_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 26
      48 1 27 1 m7a_17babab_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od26_12 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
