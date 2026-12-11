/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo08bbaCore

/-!
# Mixed Odd Chunk 11 for `[0.51425,0.515]x[1.344375,1.345312]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..16]` for `m7bblo_08bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_08bba_od12_0 :
    m7bblo_08bba_odBoxOk 12
      ⟨52, 53, 4, 35, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_1 :
    m7bblo_08bba_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_2 :
    m7bblo_08bba_odBoxOk 12
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_3 :
    m7bblo_08bba_odBoxOk 12
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_4 :
    m7bblo_08bba_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_5 :
    m7bblo_08bba_odBoxOk 12
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_6 :
    m7bblo_08bba_odBoxOk 12
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_7 :
    m7bblo_08bba_odBoxOk 12
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_8 :
    m7bblo_08bba_odBoxOk 12
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_9 :
    m7bblo_08bba_odBoxOk 12
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_10 :
    m7bblo_08bba_odBoxOk 12
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_11 :
    m7bblo_08bba_odBoxOk 12
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_12 :
    m7bblo_08bba_odBoxOk 12
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_13 :
    m7bblo_08bba_odBoxOk 12
      ⟨65, 67, 4, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_14 :
    m7bblo_08bba_odBoxOk 12
      ⟨67, 69, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_15 :
    m7bblo_08bba_odBoxOk 12
      ⟨69, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_16 :
    m7bblo_08bba_odBoxOk 12
      ⟨71, 73, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_17 :
    m7bblo_08bba_odBoxOk 12
      ⟨73, 75, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_18 :
    m7bblo_08bba_odBoxOk 12
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_19 :
    m7bblo_08bba_odBoxOk 12
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_20 :
    m7bblo_08bba_odBoxOk 12
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_21 :
    m7bblo_08bba_odBoxOk 12
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_22 :
    m7bblo_08bba_odBoxOk 12
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_23 :
    m7bblo_08bba_odBoxOk 12
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_24 :
    m7bblo_08bba_odBoxOk 12
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_25 :
    m7bblo_08bba_odBoxOk 12
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_26 :
    m7bblo_08bba_odBoxOk 12
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_27 :
    m7bblo_08bba_odBoxOk 12
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_28 :
    m7bblo_08bba_odBoxOk 12
      ⟨95, 99, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_29 :
    m7bblo_08bba_odBoxOk 12
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_30 :
    m7bblo_08bba_odBoxOk 12
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_31 :
    m7bblo_08bba_odBoxOk 12
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_32 :
    m7bblo_08bba_odBoxOk 12
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_33 :
    m7bblo_08bba_odBoxOk 12
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_34 :
    m7bblo_08bba_odBoxOk 12
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_35 :
    m7bblo_08bba_odBoxOk 12
      ⟨123, 127, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_36 :
    m7bblo_08bba_odBoxOk 12
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_37 :
    m7bblo_08bba_odBoxOk 12
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_38 :
    m7bblo_08bba_odBoxOk 12
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_39 :
    m7bblo_08bba_odBoxOk 12
      ⟨139, 147, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_40 :
    m7bblo_08bba_odBoxOk 12
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_41 :
    m7bblo_08bba_odBoxOk 12
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_42 :
    m7bblo_08bba_odBoxOk 12
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_43 :
    m7bblo_08bba_odBoxOk 12
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_44 :
    m7bblo_08bba_odBoxOk 12
      ⟨358, 371, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od12_45 :
    m7bblo_08bba_odBoxOk 12
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_08bba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_08bba_pPos m7bblo_08bba_pNeg m7bblo_08bba_pPosCol m7bblo_08bba_pNegCol
      8228 8240 21510 21525 16000 12
      48 1 13 1 m7bblo_08bba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od12_45 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bblo_08bba_od13_0 :
    m7bblo_08bba_odBoxOk 13
      ⟨56, 57, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_1 :
    m7bblo_08bba_odBoxOk 13
      ⟨57, 58, 4, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_2 :
    m7bblo_08bba_odBoxOk 13
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_3 :
    m7bblo_08bba_odBoxOk 13
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_4 :
    m7bblo_08bba_odBoxOk 13
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_5 :
    m7bblo_08bba_odBoxOk 13
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_6 :
    m7bblo_08bba_odBoxOk 13
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_7 :
    m7bblo_08bba_odBoxOk 13
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_8 :
    m7bblo_08bba_odBoxOk 13
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_9 :
    m7bblo_08bba_odBoxOk 13
      ⟨65, 67, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_10 :
    m7bblo_08bba_odBoxOk 13
      ⟨67, 69, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_11 :
    m7bblo_08bba_odBoxOk 13
      ⟨69, 71, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_12 :
    m7bblo_08bba_odBoxOk 13
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_13 :
    m7bblo_08bba_odBoxOk 13
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_14 :
    m7bblo_08bba_odBoxOk 13
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_15 :
    m7bblo_08bba_odBoxOk 13
      ⟨77, 81, 4, 29, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_16 :
    m7bblo_08bba_odBoxOk 13
      ⟨81, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_17 :
    m7bblo_08bba_odBoxOk 13
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_18 :
    m7bblo_08bba_odBoxOk 13
      ⟨89, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_19 :
    m7bblo_08bba_odBoxOk 13
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_20 :
    m7bblo_08bba_odBoxOk 13
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_21 :
    m7bblo_08bba_odBoxOk 13
      ⟨101, 109, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_22 :
    m7bblo_08bba_odBoxOk 13
      ⟨109, 117, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_23 :
    m7bblo_08bba_odBoxOk 13
      ⟨117, 125, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_24 :
    m7bblo_08bba_odBoxOk 13
      ⟨125, 133, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_25 :
    m7bblo_08bba_odBoxOk 13
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_26 :
    m7bblo_08bba_odBoxOk 13
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_27 :
    m7bblo_08bba_odBoxOk 13
      ⟨149, 157, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_28 :
    m7bblo_08bba_odBoxOk 13
      ⟨157, 173, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_29 :
    m7bblo_08bba_odBoxOk 13
      ⟨173, 189, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od13_30 :
    m7bblo_08bba_odBoxOk 13
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_08bba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_08bba_pPos m7bblo_08bba_pNeg m7bblo_08bba_pPosCol m7bblo_08bba_pNegCol
      8228 8240 21510 21525 16000 13
      48 1 14 1 m7bblo_08bba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od13_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bblo_08bba_od14_0 :
    m7bblo_08bba_odBoxOk 14
      ⟨60, 61, 4, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_1 :
    m7bblo_08bba_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_2 :
    m7bblo_08bba_odBoxOk 14
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_3 :
    m7bblo_08bba_odBoxOk 14
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_4 :
    m7bblo_08bba_odBoxOk 14
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_5 :
    m7bblo_08bba_odBoxOk 14
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_6 :
    m7bblo_08bba_odBoxOk 14
      ⟨33, 34, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_7 :
    m7bblo_08bba_odBoxOk 14
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_8 :
    m7bblo_08bba_odBoxOk 14
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_9 :
    m7bblo_08bba_odBoxOk 14
      ⟨36, 37, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_10 :
    m7bblo_08bba_odBoxOk 14
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_11 :
    m7bblo_08bba_odBoxOk 14
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_12 :
    m7bblo_08bba_odBoxOk 14
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_13 :
    m7bblo_08bba_odBoxOk 14
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_14 :
    m7bblo_08bba_odBoxOk 14
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_15 :
    m7bblo_08bba_odBoxOk 14
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_16 :
    m7bblo_08bba_odBoxOk 14
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_17 :
    m7bblo_08bba_odBoxOk 14
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_18 :
    m7bblo_08bba_odBoxOk 14
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_19 :
    m7bblo_08bba_odBoxOk 14
      ⟨23, 24, 1, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_20 :
    m7bblo_08bba_odBoxOk 14
      ⟨24, 25, 1, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_21 :
    m7bblo_08bba_odBoxOk 14
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_22 :
    m7bblo_08bba_odBoxOk 14
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_23 :
    m7bblo_08bba_odBoxOk 14
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_24 :
    m7bblo_08bba_odBoxOk 14
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_25 :
    m7bblo_08bba_odBoxOk 14
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_26 :
    m7bblo_08bba_odBoxOk 14
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_27 :
    m7bblo_08bba_odBoxOk 14
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_28 :
    m7bblo_08bba_odBoxOk 14
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_29 :
    m7bblo_08bba_odBoxOk 14
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_30 :
    m7bblo_08bba_odBoxOk 14
      ⟨34, 35, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_31 :
    m7bblo_08bba_odBoxOk 14
      ⟨35, 36, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_32 :
    m7bblo_08bba_odBoxOk 14
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_33 :
    m7bblo_08bba_odBoxOk 14
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_34 :
    m7bblo_08bba_odBoxOk 14
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_35 :
    m7bblo_08bba_odBoxOk 14
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_36 :
    m7bblo_08bba_odBoxOk 14
      ⟨44, 46, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od14_37 :
    m7bblo_08bba_odBoxOk 14
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_08bba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_08bba_pPos m7bblo_08bba_pNeg m7bblo_08bba_pPosCol m7bblo_08bba_pNegCol
      8228 8240 21510 21525 16000 14
      48 1 15 1 m7bblo_08bba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od14_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bblo_08bba_od15_0 :
    m7bblo_08bba_odBoxOk 15
      ⟨32, 33, 2, 32, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_1 :
    m7bblo_08bba_odBoxOk 15
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_2 :
    m7bblo_08bba_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_3 :
    m7bblo_08bba_odBoxOk 15
      ⟨34, 35, 2, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_4 :
    m7bblo_08bba_odBoxOk 15
      ⟨35, 36, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_5 :
    m7bblo_08bba_odBoxOk 15
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_6 :
    m7bblo_08bba_odBoxOk 15
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_7 :
    m7bblo_08bba_odBoxOk 15
      ⟨38, 39, 2, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_8 :
    m7bblo_08bba_odBoxOk 15
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_9 :
    m7bblo_08bba_odBoxOk 15
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_10 :
    m7bblo_08bba_odBoxOk 15
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_11 :
    m7bblo_08bba_odBoxOk 15
      ⟨21, 22, 1, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_12 :
    m7bblo_08bba_odBoxOk 15
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_13 :
    m7bblo_08bba_odBoxOk 15
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_14 :
    m7bblo_08bba_odBoxOk 15
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_15 :
    m7bblo_08bba_odBoxOk 15
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_16 :
    m7bblo_08bba_odBoxOk 15
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_17 :
    m7bblo_08bba_odBoxOk 15
      ⟨27, 29, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_18 :
    m7bblo_08bba_odBoxOk 15
      ⟨29, 31, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_19 :
    m7bblo_08bba_odBoxOk 15
      ⟨31, 33, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_20 :
    m7bblo_08bba_odBoxOk 15
      ⟨33, 35, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_21 :
    m7bblo_08bba_odBoxOk 15
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_22 :
    m7bblo_08bba_odBoxOk 15
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_23 :
    m7bblo_08bba_odBoxOk 15
      ⟨39, 43, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_24 :
    m7bblo_08bba_odBoxOk 15
      ⟨43, 47, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od15_25 :
    m7bblo_08bba_odBoxOk 15
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_08bba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_08bba_pPos m7bblo_08bba_pNeg m7bblo_08bba_pPosCol m7bblo_08bba_pNegCol
      8228 8240 21510 21525 16000 15
      48 1 16 1 m7bblo_08bba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od15_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bblo_08bba_od16_0 :
    m7bblo_08bba_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_1 :
    m7bblo_08bba_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_2 :
    m7bblo_08bba_odBoxOk 16
      ⟨70, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_3 :
    m7bblo_08bba_odBoxOk 16
      ⟨71, 73, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_4 :
    m7bblo_08bba_odBoxOk 16
      ⟨73, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_5 :
    m7bblo_08bba_odBoxOk 16
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_6 :
    m7bblo_08bba_odBoxOk 16
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_7 :
    m7bblo_08bba_odBoxOk 16
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_8 :
    m7bblo_08bba_odBoxOk 16
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_9 :
    m7bblo_08bba_odBoxOk 16
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_10 :
    m7bblo_08bba_odBoxOk 16
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_11 :
    m7bblo_08bba_odBoxOk 16
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_12 :
    m7bblo_08bba_odBoxOk 16
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_13 :
    m7bblo_08bba_odBoxOk 16
      ⟨91, 95, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_14 :
    m7bblo_08bba_odBoxOk 16
      ⟨95, 99, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_15 :
    m7bblo_08bba_odBoxOk 16
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_16 :
    m7bblo_08bba_odBoxOk 16
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_17 :
    m7bblo_08bba_odBoxOk 16
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_18 :
    m7bblo_08bba_odBoxOk 16
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_19 :
    m7bblo_08bba_odBoxOk 16
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_20 :
    m7bblo_08bba_odBoxOk 16
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_21 :
    m7bblo_08bba_odBoxOk 16
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_22 :
    m7bblo_08bba_odBoxOk 16
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_23 :
    m7bblo_08bba_odBoxOk 16
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_24 :
    m7bblo_08bba_odBoxOk 16
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_25 :
    m7bblo_08bba_odBoxOk 16
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_26 :
    m7bblo_08bba_odBoxOk 16
      ⟨143, 151, 4, 13, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_27 :
    m7bblo_08bba_odBoxOk 16
      ⟨151, 159, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_28 :
    m7bblo_08bba_odBoxOk 16
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_29 :
    m7bblo_08bba_odBoxOk 16
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_30 :
    m7bblo_08bba_odBoxOk 16
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_08bba_od16_31 :
    m7bblo_08bba_odBoxOk 16
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_08bba_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_08bba_pPos m7bblo_08bba_pNeg m7bblo_08bba_pPosCol m7bblo_08bba_pNegCol
      8228 8240 21510 21525 16000 16
      48 1 17 1 m7bblo_08bba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_08bba_od16_31 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
