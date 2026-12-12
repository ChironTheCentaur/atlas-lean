/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaCore

/-!
# Mixed Odd Chunk 11 for `[0.511625,0.512]x[1.32875,1.329375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [13..19]` for `m5b_35bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_35bbbba_od13_0 :
    m5b_35bbbba_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_1 :
    m5b_35bbbba_odBoxOk 13
      ⟨57, 58, 4, 34, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_2 :
    m5b_35bbbba_odBoxOk 13
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_3 :
    m5b_35bbbba_odBoxOk 13
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_4 :
    m5b_35bbbba_odBoxOk 13
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_5 :
    m5b_35bbbba_odBoxOk 13
      ⟨61, 62, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_6 :
    m5b_35bbbba_odBoxOk 13
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_7 :
    m5b_35bbbba_odBoxOk 13
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_8 :
    m5b_35bbbba_odBoxOk 13
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_9 :
    m5b_35bbbba_odBoxOk 13
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_10 :
    m5b_35bbbba_odBoxOk 13
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_11 :
    m5b_35bbbba_odBoxOk 13
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_12 :
    m5b_35bbbba_odBoxOk 13
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_13 :
    m5b_35bbbba_odBoxOk 13
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_14 :
    m5b_35bbbba_odBoxOk 13
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_15 :
    m5b_35bbbba_odBoxOk 13
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_16 :
    m5b_35bbbba_odBoxOk 13
      ⟨73, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_17 :
    m5b_35bbbba_odBoxOk 13
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_18 :
    m5b_35bbbba_odBoxOk 13
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_19 :
    m5b_35bbbba_odBoxOk 13
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_20 :
    m5b_35bbbba_odBoxOk 13
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_21 :
    m5b_35bbbba_odBoxOk 13
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_22 :
    m5b_35bbbba_odBoxOk 13
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_23 :
    m5b_35bbbba_odBoxOk 13
      ⟨87, 91, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_24 :
    m5b_35bbbba_odBoxOk 13
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_25 :
    m5b_35bbbba_odBoxOk 13
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_26 :
    m5b_35bbbba_odBoxOk 13
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_27 :
    m5b_35bbbba_odBoxOk 13
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_28 :
    m5b_35bbbba_odBoxOk 13
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_29 :
    m5b_35bbbba_odBoxOk 13
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_30 :
    m5b_35bbbba_odBoxOk 13
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_31 :
    m5b_35bbbba_odBoxOk 13
      ⟨119, 123, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_32 :
    m5b_35bbbba_odBoxOk 13
      ⟨123, 127, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_33 :
    m5b_35bbbba_odBoxOk 13
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_34 :
    m5b_35bbbba_odBoxOk 13
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_35 :
    m5b_35bbbba_odBoxOk 13
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_36 :
    m5b_35bbbba_odBoxOk 13
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_37 :
    m5b_35bbbba_odBoxOk 13
      ⟨159, 167, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_38 :
    m5b_35bbbba_odBoxOk 13
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_39 :
    m5b_35bbbba_odBoxOk 13
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od13_40 :
    m5b_35bbbba_odBoxOk 13
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_35bbbba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 13
      48 1 14 1 m5b_35bbbba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od13_40 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od14_0 :
    m5b_35bbbba_odBoxOk 14
      ⟨60, 61, 4, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_1 :
    m5b_35bbbba_odBoxOk 14
      ⟨61, 62, 4, 33, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_2 :
    m5b_35bbbba_odBoxOk 14
      ⟨62, 63, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_3 :
    m5b_35bbbba_odBoxOk 14
      ⟨63, 65, 4, 33, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_4 :
    m5b_35bbbba_odBoxOk 14
      ⟨65, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_5 :
    m5b_35bbbba_odBoxOk 14
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_6 :
    m5b_35bbbba_odBoxOk 14
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_7 :
    m5b_35bbbba_odBoxOk 14
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_8 :
    m5b_35bbbba_odBoxOk 14
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_9 :
    m5b_35bbbba_odBoxOk 14
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_10 :
    m5b_35bbbba_odBoxOk 14
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_11 :
    m5b_35bbbba_odBoxOk 14
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_12 :
    m5b_35bbbba_odBoxOk 14
      ⟨81, 85, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_13 :
    m5b_35bbbba_odBoxOk 14
      ⟨85, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_14 :
    m5b_35bbbba_odBoxOk 14
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_15 :
    m5b_35bbbba_odBoxOk 14
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_16 :
    m5b_35bbbba_odBoxOk 14
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_17 :
    m5b_35bbbba_odBoxOk 14
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_18 :
    m5b_35bbbba_odBoxOk 14
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_19 :
    m5b_35bbbba_odBoxOk 14
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_20 :
    m5b_35bbbba_odBoxOk 14
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_21 :
    m5b_35bbbba_odBoxOk 14
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_22 :
    m5b_35bbbba_odBoxOk 14
      ⟨121, 125, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_23 :
    m5b_35bbbba_odBoxOk 14
      ⟨125, 133, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_24 :
    m5b_35bbbba_odBoxOk 14
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_25 :
    m5b_35bbbba_odBoxOk 14
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_26 :
    m5b_35bbbba_odBoxOk 14
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_27 :
    m5b_35bbbba_odBoxOk 14
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_28 :
    m5b_35bbbba_odBoxOk 14
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_29 :
    m5b_35bbbba_odBoxOk 14
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od14_30 :
    m5b_35bbbba_odBoxOk 14
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_35bbbba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 14
      48 1 15 1 m5b_35bbbba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od14_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od15_0 :
    m5b_35bbbba_odBoxOk 15
      ⟨32, 33, 2, 32, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_1 :
    m5b_35bbbba_odBoxOk 15
      ⟨66, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_2 :
    m5b_35bbbba_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_3 :
    m5b_35bbbba_odBoxOk 15
      ⟨68, 69, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_4 :
    m5b_35bbbba_odBoxOk 15
      ⟨69, 70, 4, 31, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_5 :
    m5b_35bbbba_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_6 :
    m5b_35bbbba_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_7 :
    m5b_35bbbba_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_8 :
    m5b_35bbbba_odBoxOk 15
      ⟨73, 74, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_9 :
    m5b_35bbbba_odBoxOk 15
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_10 :
    m5b_35bbbba_odBoxOk 15
      ⟨75, 76, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_11 :
    m5b_35bbbba_odBoxOk 15
      ⟨76, 77, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_12 :
    m5b_35bbbba_odBoxOk 15
      ⟨77, 78, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_13 :
    m5b_35bbbba_odBoxOk 15
      ⟨39, 40, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_14 :
    m5b_35bbbba_odBoxOk 15
      ⟨40, 41, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_15 :
    m5b_35bbbba_odBoxOk 15
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_16 :
    m5b_35bbbba_odBoxOk 15
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_17 :
    m5b_35bbbba_odBoxOk 15
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_18 :
    m5b_35bbbba_odBoxOk 15
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_19 :
    m5b_35bbbba_odBoxOk 15
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_20 :
    m5b_35bbbba_odBoxOk 15
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_21 :
    m5b_35bbbba_odBoxOk 15
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_22 :
    m5b_35bbbba_odBoxOk 15
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_23 :
    m5b_35bbbba_odBoxOk 15
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_24 :
    m5b_35bbbba_odBoxOk 15
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_25 :
    m5b_35bbbba_odBoxOk 15
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_26 :
    m5b_35bbbba_odBoxOk 15
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_27 :
    m5b_35bbbba_odBoxOk 15
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_28 :
    m5b_35bbbba_odBoxOk 15
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_29 :
    m5b_35bbbba_odBoxOk 15
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_30 :
    m5b_35bbbba_odBoxOk 15
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_31 :
    m5b_35bbbba_odBoxOk 15
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_32 :
    m5b_35bbbba_odBoxOk 15
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_33 :
    m5b_35bbbba_odBoxOk 15
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_34 :
    m5b_35bbbba_odBoxOk 15
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_35 :
    m5b_35bbbba_odBoxOk 15
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_36 :
    m5b_35bbbba_odBoxOk 15
      ⟨178, 185, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od15_37 :
    m5b_35bbbba_odBoxOk 15
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5b_35bbbba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 15
      48 1 16 1 m5b_35bbbba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od15_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od16_0 :
    m5b_35bbbba_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_1 :
    m5b_35bbbba_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_2 :
    m5b_35bbbba_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_3 :
    m5b_35bbbba_odBoxOk 16
      ⟨71, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_4 :
    m5b_35bbbba_odBoxOk 16
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_5 :
    m5b_35bbbba_odBoxOk 16
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_6 :
    m5b_35bbbba_odBoxOk 16
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_7 :
    m5b_35bbbba_odBoxOk 16
      ⟨79, 83, 4, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_8 :
    m5b_35bbbba_odBoxOk 16
      ⟨83, 87, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_9 :
    m5b_35bbbba_odBoxOk 16
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_10 :
    m5b_35bbbba_odBoxOk 16
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_11 :
    m5b_35bbbba_odBoxOk 16
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_12 :
    m5b_35bbbba_odBoxOk 16
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_13 :
    m5b_35bbbba_odBoxOk 16
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_14 :
    m5b_35bbbba_odBoxOk 16
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_15 :
    m5b_35bbbba_odBoxOk 16
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_16 :
    m5b_35bbbba_odBoxOk 16
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_17 :
    m5b_35bbbba_odBoxOk 16
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_18 :
    m5b_35bbbba_odBoxOk 16
      ⟨123, 127, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_19 :
    m5b_35bbbba_odBoxOk 16
      ⟨127, 135, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_20 :
    m5b_35bbbba_odBoxOk 16
      ⟨135, 143, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_21 :
    m5b_35bbbba_odBoxOk 16
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_22 :
    m5b_35bbbba_odBoxOk 16
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_23 :
    m5b_35bbbba_odBoxOk 16
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_24 :
    m5b_35bbbba_odBoxOk 16
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_25 :
    m5b_35bbbba_odBoxOk 16
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od16_26 :
    m5b_35bbbba_odBoxOk 16
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_35bbbba_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 16
      48 1 17 1 m5b_35bbbba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od16_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od17_0 :
    m5b_35bbbba_odBoxOk 17
      ⟨36, 37, 2, 30, 6, 3, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_1 :
    m5b_35bbbba_odBoxOk 17
      ⟨74, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_2 :
    m5b_35bbbba_odBoxOk 17
      ⟨75, 77, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_3 :
    m5b_35bbbba_odBoxOk 17
      ⟨77, 79, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_4 :
    m5b_35bbbba_odBoxOk 17
      ⟨79, 81, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_5 :
    m5b_35bbbba_odBoxOk 17
      ⟨81, 82, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_6 :
    m5b_35bbbba_odBoxOk 17
      ⟨82, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_7 :
    m5b_35bbbba_odBoxOk 17
      ⟨83, 84, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_8 :
    m5b_35bbbba_odBoxOk 17
      ⟨42, 43, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_9 :
    m5b_35bbbba_odBoxOk 17
      ⟨43, 44, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_10 :
    m5b_35bbbba_odBoxOk 17
      ⟨44, 45, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_11 :
    m5b_35bbbba_odBoxOk 17
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_12 :
    m5b_35bbbba_odBoxOk 17
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_13 :
    m5b_35bbbba_odBoxOk 17
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_14 :
    m5b_35bbbba_odBoxOk 17
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_15 :
    m5b_35bbbba_odBoxOk 17
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_16 :
    m5b_35bbbba_odBoxOk 17
      ⟨25, 26, 1, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_17 :
    m5b_35bbbba_odBoxOk 17
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_18 :
    m5b_35bbbba_odBoxOk 17
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_19 :
    m5b_35bbbba_odBoxOk 17
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_20 :
    m5b_35bbbba_odBoxOk 17
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_21 :
    m5b_35bbbba_odBoxOk 17
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_22 :
    m5b_35bbbba_odBoxOk 17
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_23 :
    m5b_35bbbba_odBoxOk 17
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_24 :
    m5b_35bbbba_odBoxOk 17
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_25 :
    m5b_35bbbba_odBoxOk 17
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_26 :
    m5b_35bbbba_odBoxOk 17
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_27 :
    m5b_35bbbba_odBoxOk 17
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_28 :
    m5b_35bbbba_odBoxOk 17
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_29 :
    m5b_35bbbba_odBoxOk 17
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_30 :
    m5b_35bbbba_odBoxOk 17
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od17_31 :
    m5b_35bbbba_odBoxOk 17
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5b_35bbbba_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 17
      48 1 18 1 m5b_35bbbba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od17_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od18_0 :
    m5b_35bbbba_odBoxOk 18
      ⟨76, 77, 4, 29, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_1 :
    m5b_35bbbba_odBoxOk 18
      ⟨77, 79, 4, 29, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_2 :
    m5b_35bbbba_odBoxOk 18
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_3 :
    m5b_35bbbba_odBoxOk 18
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_4 :
    m5b_35bbbba_odBoxOk 18
      ⟨83, 87, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_5 :
    m5b_35bbbba_odBoxOk 18
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_6 :
    m5b_35bbbba_odBoxOk 18
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_7 :
    m5b_35bbbba_odBoxOk 18
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_8 :
    m5b_35bbbba_odBoxOk 18
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_9 :
    m5b_35bbbba_odBoxOk 18
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_10 :
    m5b_35bbbba_odBoxOk 18
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_11 :
    m5b_35bbbba_odBoxOk 18
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_12 :
    m5b_35bbbba_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_13 :
    m5b_35bbbba_odBoxOk 18
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_14 :
    m5b_35bbbba_odBoxOk 18
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_15 :
    m5b_35bbbba_odBoxOk 18
      ⟨127, 135, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_16 :
    m5b_35bbbba_odBoxOk 18
      ⟨135, 143, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_17 :
    m5b_35bbbba_odBoxOk 18
      ⟨143, 151, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_18 :
    m5b_35bbbba_odBoxOk 18
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_19 :
    m5b_35bbbba_odBoxOk 18
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_20 :
    m5b_35bbbba_odBoxOk 18
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_21 :
    m5b_35bbbba_odBoxOk 18
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od18_22 :
    m5b_35bbbba_odBoxOk 18
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_35bbbba_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 18
      48 1 19 1 m5b_35bbbba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od18_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od19_0 :
    m5b_35bbbba_odBoxOk 19
      ⟨40, 41, 2, 28, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_1 :
    m5b_35bbbba_odBoxOk 19
      ⟨82, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_2 :
    m5b_35bbbba_odBoxOk 19
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_3 :
    m5b_35bbbba_odBoxOk 19
      ⟨85, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_4 :
    m5b_35bbbba_odBoxOk 19
      ⟨87, 89, 4, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_5 :
    m5b_35bbbba_odBoxOk 19
      ⟨89, 91, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_6 :
    m5b_35bbbba_odBoxOk 19
      ⟨91, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_7 :
    m5b_35bbbba_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_8 :
    m5b_35bbbba_odBoxOk 19
      ⟨95, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_9 :
    m5b_35bbbba_odBoxOk 19
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_10 :
    m5b_35bbbba_odBoxOk 19
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_11 :
    m5b_35bbbba_odBoxOk 19
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_12 :
    m5b_35bbbba_odBoxOk 19
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_13 :
    m5b_35bbbba_odBoxOk 19
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_14 :
    m5b_35bbbba_odBoxOk 19
      ⟨107, 111, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_15 :
    m5b_35bbbba_odBoxOk 19
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_16 :
    m5b_35bbbba_odBoxOk 19
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_17 :
    m5b_35bbbba_odBoxOk 19
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_18 :
    m5b_35bbbba_odBoxOk 19
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_19 :
    m5b_35bbbba_odBoxOk 19
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_20 :
    m5b_35bbbba_odBoxOk 19
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_21 :
    m5b_35bbbba_odBoxOk 19
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_22 :
    m5b_35bbbba_odBoxOk 19
      ⟨139, 147, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_23 :
    m5b_35bbbba_odBoxOk 19
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_24 :
    m5b_35bbbba_odBoxOk 19
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_25 :
    m5b_35bbbba_odBoxOk 19
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_26 :
    m5b_35bbbba_odBoxOk 19
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_27 :
    m5b_35bbbba_odBoxOk 19
      ⟨358, 371, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od19_28 :
    m5b_35bbbba_odBoxOk 19
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5b_35bbbba_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 19
      48 1 20 1 m5b_35bbbba_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od19_28 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
