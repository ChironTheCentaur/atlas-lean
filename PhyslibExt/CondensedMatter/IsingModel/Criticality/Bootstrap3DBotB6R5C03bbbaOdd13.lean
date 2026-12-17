/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbaCore

/-!
# Mixed Odd Chunk 13 for `[0.517613,0.517656]x[1.3993,1.3994]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [24..39]` for `b6r5c_03bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5c_03bbba_od24_0 :
    b6r5c_03bbba_odBoxOk 24
      ⟨100, 101, 4, 23, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_1 :
    b6r5c_03bbba_odBoxOk 24
      ⟨101, 102, 4, 23, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_2 :
    b6r5c_03bbba_odBoxOk 24
      ⟨102, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_3 :
    b6r5c_03bbba_odBoxOk 24
      ⟨103, 104, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_4 :
    b6r5c_03bbba_odBoxOk 24
      ⟨52, 53, 2, 22, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_5 :
    b6r5c_03bbba_odBoxOk 24
      ⟨53, 54, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_6 :
    b6r5c_03bbba_odBoxOk 24
      ⟨54, 55, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_7 :
    b6r5c_03bbba_odBoxOk 24
      ⟨55, 56, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_8 :
    b6r5c_03bbba_odBoxOk 24
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_9 :
    b6r5c_03bbba_odBoxOk 24
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_10 :
    b6r5c_03bbba_odBoxOk 24
      ⟨58, 59, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_11 :
    b6r5c_03bbba_odBoxOk 24
      ⟨59, 60, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_12 :
    b6r5c_03bbba_odBoxOk 24
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_13 :
    b6r5c_03bbba_odBoxOk 24
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_14 :
    b6r5c_03bbba_odBoxOk 24
      ⟨62, 63, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_15 :
    b6r5c_03bbba_odBoxOk 24
      ⟨63, 64, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_16 :
    b6r5c_03bbba_odBoxOk 24
      ⟨32, 33, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_17 :
    b6r5c_03bbba_odBoxOk 24
      ⟨33, 34, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_18 :
    b6r5c_03bbba_odBoxOk 24
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_19 :
    b6r5c_03bbba_odBoxOk 24
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_20 :
    b6r5c_03bbba_odBoxOk 24
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_21 :
    b6r5c_03bbba_odBoxOk 24
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_22 :
    b6r5c_03bbba_odBoxOk 24
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_23 :
    b6r5c_03bbba_odBoxOk 24
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_24 :
    b6r5c_03bbba_odBoxOk 24
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_25 :
    b6r5c_03bbba_odBoxOk 24
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_26 :
    b6r5c_03bbba_odBoxOk 24
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_27 :
    b6r5c_03bbba_odBoxOk 24
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_28 :
    b6r5c_03bbba_odBoxOk 24
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od24_29 :
    b6r5c_03bbba_odBoxOk 24
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03bbba_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 24
      48 1 25 1 b6r5c_03bbba_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od24_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbba_od25_0 :
    b6r5c_03bbba_odBoxOk 25
      ⟨104, 105, 4, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_1 :
    b6r5c_03bbba_odBoxOk 25
      ⟨105, 106, 4, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_2 :
    b6r5c_03bbba_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_3 :
    b6r5c_03bbba_odBoxOk 25
      ⟨107, 109, 4, 22, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_4 :
    b6r5c_03bbba_odBoxOk 25
      ⟨109, 111, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_5 :
    b6r5c_03bbba_odBoxOk 25
      ⟨111, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_6 :
    b6r5c_03bbba_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_7 :
    b6r5c_03bbba_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_8 :
    b6r5c_03bbba_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_9 :
    b6r5c_03bbba_odBoxOk 25
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_10 :
    b6r5c_03bbba_odBoxOk 25
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_11 :
    b6r5c_03bbba_odBoxOk 25
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_12 :
    b6r5c_03bbba_odBoxOk 25
      ⟨125, 127, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_13 :
    b6r5c_03bbba_odBoxOk 25
      ⟨127, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_14 :
    b6r5c_03bbba_odBoxOk 25
      ⟨129, 133, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_15 :
    b6r5c_03bbba_odBoxOk 25
      ⟨133, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_16 :
    b6r5c_03bbba_odBoxOk 25
      ⟨137, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_17 :
    b6r5c_03bbba_odBoxOk 25
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_18 :
    b6r5c_03bbba_odBoxOk 25
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_19 :
    b6r5c_03bbba_odBoxOk 25
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_20 :
    b6r5c_03bbba_odBoxOk 25
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_21 :
    b6r5c_03bbba_odBoxOk 25
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_22 :
    b6r5c_03bbba_odBoxOk 25
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_23 :
    b6r5c_03bbba_odBoxOk 25
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_24 :
    b6r5c_03bbba_odBoxOk 25
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_25 :
    b6r5c_03bbba_odBoxOk 25
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_26 :
    b6r5c_03bbba_odBoxOk 25
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_27 :
    b6r5c_03bbba_odBoxOk 25
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_28 :
    b6r5c_03bbba_odBoxOk 25
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od25_29 :
    b6r5c_03bbba_odBoxOk 25
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03bbba_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 25
      48 1 26 1 b6r5c_03bbba_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od25_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbba_od26_0 :
    b6r5c_03bbba_odBoxOk 26
      ⟨108, 109, 4, 21, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_1 :
    b6r5c_03bbba_odBoxOk 26
      ⟨109, 110, 4, 21, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_2 :
    b6r5c_03bbba_odBoxOk 26
      ⟨110, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_3 :
    b6r5c_03bbba_odBoxOk 26
      ⟨111, 113, 4, 21, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_4 :
    b6r5c_03bbba_odBoxOk 26
      ⟨113, 115, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_5 :
    b6r5c_03bbba_odBoxOk 26
      ⟨115, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_6 :
    b6r5c_03bbba_odBoxOk 26
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_7 :
    b6r5c_03bbba_odBoxOk 26
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_8 :
    b6r5c_03bbba_odBoxOk 26
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_9 :
    b6r5c_03bbba_odBoxOk 26
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_10 :
    b6r5c_03bbba_odBoxOk 26
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_11 :
    b6r5c_03bbba_odBoxOk 26
      ⟨127, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_12 :
    b6r5c_03bbba_odBoxOk 26
      ⟨129, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_13 :
    b6r5c_03bbba_odBoxOk 26
      ⟨131, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_14 :
    b6r5c_03bbba_odBoxOk 26
      ⟨133, 135, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_15 :
    b6r5c_03bbba_odBoxOk 26
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_16 :
    b6r5c_03bbba_odBoxOk 26
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_17 :
    b6r5c_03bbba_odBoxOk 26
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_18 :
    b6r5c_03bbba_odBoxOk 26
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_19 :
    b6r5c_03bbba_odBoxOk 26
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_20 :
    b6r5c_03bbba_odBoxOk 26
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_21 :
    b6r5c_03bbba_odBoxOk 26
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_22 :
    b6r5c_03bbba_odBoxOk 26
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_23 :
    b6r5c_03bbba_odBoxOk 26
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_24 :
    b6r5c_03bbba_odBoxOk 26
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_25 :
    b6r5c_03bbba_odBoxOk 26
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_26 :
    b6r5c_03bbba_odBoxOk 26
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_27 :
    b6r5c_03bbba_odBoxOk 26
      ⟨183, 191, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od26_28 :
    b6r5c_03bbba_odBoxOk 26
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03bbba_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 26
      48 1 27 1 b6r5c_03bbba_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od26_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbba_od27_0 :
    b6r5c_03bbba_odBoxOk 27
      ⟨56, 57, 2, 20, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_1 :
    b6r5c_03bbba_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_2 :
    b6r5c_03bbba_odBoxOk 27
      ⟨115, 117, 4, 20, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_3 :
    b6r5c_03bbba_odBoxOk 27
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_4 :
    b6r5c_03bbba_odBoxOk 27
      ⟨119, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_5 :
    b6r5c_03bbba_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_6 :
    b6r5c_03bbba_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_7 :
    b6r5c_03bbba_odBoxOk 27
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_8 :
    b6r5c_03bbba_odBoxOk 27
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_9 :
    b6r5c_03bbba_odBoxOk 27
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_10 :
    b6r5c_03bbba_odBoxOk 27
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_11 :
    b6r5c_03bbba_odBoxOk 27
      ⟨133, 137, 4, 15, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_12 :
    b6r5c_03bbba_odBoxOk 27
      ⟨137, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_13 :
    b6r5c_03bbba_odBoxOk 27
      ⟨141, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_14 :
    b6r5c_03bbba_odBoxOk 27
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_15 :
    b6r5c_03bbba_odBoxOk 27
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_16 :
    b6r5c_03bbba_odBoxOk 27
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_17 :
    b6r5c_03bbba_odBoxOk 27
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_18 :
    b6r5c_03bbba_odBoxOk 27
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_19 :
    b6r5c_03bbba_odBoxOk 27
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_20 :
    b6r5c_03bbba_odBoxOk 27
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_21 :
    b6r5c_03bbba_odBoxOk 27
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_22 :
    b6r5c_03bbba_odBoxOk 27
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_23 :
    b6r5c_03bbba_odBoxOk 27
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_24 :
    b6r5c_03bbba_odBoxOk 27
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od27_25 :
    b6r5c_03bbba_odBoxOk 27
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03bbba_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 27
      48 1 28 1 b6r5c_03bbba_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od27_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbba_od28_0 :
    b6r5c_03bbba_odBoxOk 28
      ⟨58, 59, 2, 19, 10, 4, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_1 :
    b6r5c_03bbba_odBoxOk 28
      ⟨118, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_2 :
    b6r5c_03bbba_odBoxOk 28
      ⟨119, 121, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_3 :
    b6r5c_03bbba_odBoxOk 28
      ⟨121, 123, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_4 :
    b6r5c_03bbba_odBoxOk 28
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_5 :
    b6r5c_03bbba_odBoxOk 28
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_6 :
    b6r5c_03bbba_odBoxOk 28
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_7 :
    b6r5c_03bbba_odBoxOk 28
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_8 :
    b6r5c_03bbba_odBoxOk 28
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_9 :
    b6r5c_03bbba_odBoxOk 28
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_10 :
    b6r5c_03bbba_odBoxOk 28
      ⟨135, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_11 :
    b6r5c_03bbba_odBoxOk 28
      ⟨137, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_12 :
    b6r5c_03bbba_odBoxOk 28
      ⟨139, 143, 4, 14, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_13 :
    b6r5c_03bbba_odBoxOk 28
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_14 :
    b6r5c_03bbba_odBoxOk 28
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_15 :
    b6r5c_03bbba_odBoxOk 28
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_16 :
    b6r5c_03bbba_odBoxOk 28
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_17 :
    b6r5c_03bbba_odBoxOk 28
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_18 :
    b6r5c_03bbba_odBoxOk 28
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_19 :
    b6r5c_03bbba_odBoxOk 28
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_20 :
    b6r5c_03bbba_odBoxOk 28
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_21 :
    b6r5c_03bbba_odBoxOk 28
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_22 :
    b6r5c_03bbba_odBoxOk 28
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_23 :
    b6r5c_03bbba_odBoxOk 28
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od28_24 :
    b6r5c_03bbba_odBoxOk 28
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03bbba_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 28
      48 1 29 1 b6r5c_03bbba_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od28_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbba_od29_0 :
    b6r5c_03bbba_odBoxOk 29
      ⟨60, 61, 2, 18, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_1 :
    b6r5c_03bbba_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_2 :
    b6r5c_03bbba_odBoxOk 29
      ⟨123, 125, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_3 :
    b6r5c_03bbba_odBoxOk 29
      ⟨125, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_4 :
    b6r5c_03bbba_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_5 :
    b6r5c_03bbba_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_6 :
    b6r5c_03bbba_odBoxOk 29
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_7 :
    b6r5c_03bbba_odBoxOk 29
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_8 :
    b6r5c_03bbba_odBoxOk 29
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_9 :
    b6r5c_03bbba_odBoxOk 29
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_10 :
    b6r5c_03bbba_odBoxOk 29
      ⟨139, 143, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_11 :
    b6r5c_03bbba_odBoxOk 29
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_12 :
    b6r5c_03bbba_odBoxOk 29
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_13 :
    b6r5c_03bbba_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_14 :
    b6r5c_03bbba_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_15 :
    b6r5c_03bbba_odBoxOk 29
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_16 :
    b6r5c_03bbba_odBoxOk 29
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_17 :
    b6r5c_03bbba_odBoxOk 29
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_18 :
    b6r5c_03bbba_odBoxOk 29
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_19 :
    b6r5c_03bbba_odBoxOk 29
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_20 :
    b6r5c_03bbba_odBoxOk 29
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_21 :
    b6r5c_03bbba_odBoxOk 29
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od29_22 :
    b6r5c_03bbba_odBoxOk 29
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03bbba_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 29
      48 1 30 1 b6r5c_03bbba_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od29_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbba_od30_0 :
    b6r5c_03bbba_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_1 :
    b6r5c_03bbba_odBoxOk 30
      ⟨126, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_2 :
    b6r5c_03bbba_odBoxOk 30
      ⟨127, 129, 4, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_3 :
    b6r5c_03bbba_odBoxOk 30
      ⟨129, 131, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_4 :
    b6r5c_03bbba_odBoxOk 30
      ⟨131, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_5 :
    b6r5c_03bbba_odBoxOk 30
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_6 :
    b6r5c_03bbba_odBoxOk 30
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_7 :
    b6r5c_03bbba_odBoxOk 30
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_8 :
    b6r5c_03bbba_odBoxOk 30
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_9 :
    b6r5c_03bbba_odBoxOk 30
      ⟨141, 143, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_10 :
    b6r5c_03bbba_odBoxOk 30
      ⟨143, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_11 :
    b6r5c_03bbba_odBoxOk 30
      ⟨145, 149, 4, 12, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_12 :
    b6r5c_03bbba_odBoxOk 30
      ⟨149, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_13 :
    b6r5c_03bbba_odBoxOk 30
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_14 :
    b6r5c_03bbba_odBoxOk 30
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_15 :
    b6r5c_03bbba_odBoxOk 30
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_16 :
    b6r5c_03bbba_odBoxOk 30
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_17 :
    b6r5c_03bbba_odBoxOk 30
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_18 :
    b6r5c_03bbba_odBoxOk 30
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_19 :
    b6r5c_03bbba_odBoxOk 30
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_20 :
    b6r5c_03bbba_odBoxOk 30
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od30_21 :
    b6r5c_03bbba_odBoxOk 30
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03bbba_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 30
      48 1 31 1 b6r5c_03bbba_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od30_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbba_od31_0 :
    b6r5c_03bbba_odBoxOk 31
      ⟨64, 65, 2, 16, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_1 :
    b6r5c_03bbba_odBoxOk 31
      ⟨130, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_2 :
    b6r5c_03bbba_odBoxOk 31
      ⟨131, 133, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_3 :
    b6r5c_03bbba_odBoxOk 31
      ⟨133, 135, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_4 :
    b6r5c_03bbba_odBoxOk 31
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_5 :
    b6r5c_03bbba_odBoxOk 31
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_6 :
    b6r5c_03bbba_odBoxOk 31
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_7 :
    b6r5c_03bbba_odBoxOk 31
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_8 :
    b6r5c_03bbba_odBoxOk 31
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_9 :
    b6r5c_03bbba_odBoxOk 31
      ⟨145, 149, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_10 :
    b6r5c_03bbba_odBoxOk 31
      ⟨149, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_11 :
    b6r5c_03bbba_odBoxOk 31
      ⟨153, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_12 :
    b6r5c_03bbba_odBoxOk 31
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_13 :
    b6r5c_03bbba_odBoxOk 31
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_14 :
    b6r5c_03bbba_odBoxOk 31
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_15 :
    b6r5c_03bbba_odBoxOk 31
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_16 :
    b6r5c_03bbba_odBoxOk 31
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_17 :
    b6r5c_03bbba_odBoxOk 31
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_18 :
    b6r5c_03bbba_odBoxOk 31
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_19 :
    b6r5c_03bbba_odBoxOk 31
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od31_20 :
    b6r5c_03bbba_odBoxOk 31
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03bbba_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 31
      48 1 32 1 b6r5c_03bbba_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od31_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbba_od32_0 :
    b6r5c_03bbba_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od32_1 :
    b6r5c_03bbba_odBoxOk 32
      ⟨134, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od32_2 :
    b6r5c_03bbba_odBoxOk 32
      ⟨135, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od32_3 :
    b6r5c_03bbba_odBoxOk 32
      ⟨137, 139, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od32_4 :
    b6r5c_03bbba_odBoxOk 32
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od32_5 :
    b6r5c_03bbba_odBoxOk 32
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od32_6 :
    b6r5c_03bbba_odBoxOk 32
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od32_7 :
    b6r5c_03bbba_odBoxOk 32
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od32_8 :
    b6r5c_03bbba_odBoxOk 32
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od32_9 :
    b6r5c_03bbba_odBoxOk 32
      ⟨149, 151, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od32_10 :
    b6r5c_03bbba_odBoxOk 32
      ⟨151, 155, 4, 11, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od32_11 :
    b6r5c_03bbba_odBoxOk 32
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od32_12 :
    b6r5c_03bbba_odBoxOk 32
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od32_13 :
    b6r5c_03bbba_odBoxOk 32
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od32_14 :
    b6r5c_03bbba_odBoxOk 32
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od32_15 :
    b6r5c_03bbba_odBoxOk 32
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od32_16 :
    b6r5c_03bbba_odBoxOk 32
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od32_17 :
    b6r5c_03bbba_odBoxOk 32
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od32_18 :
    b6r5c_03bbba_odBoxOk 32
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od32_19 :
    b6r5c_03bbba_odBoxOk 32
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03bbba_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 32
      48 1 33 1 b6r5c_03bbba_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od32_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbba_od33_0 :
    b6r5c_03bbba_odBoxOk 33
      ⟨68, 69, 2, 14, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od33_1 :
    b6r5c_03bbba_odBoxOk 33
      ⟨138, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od33_2 :
    b6r5c_03bbba_odBoxOk 33
      ⟨139, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od33_3 :
    b6r5c_03bbba_odBoxOk 33
      ⟨141, 143, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od33_4 :
    b6r5c_03bbba_odBoxOk 33
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od33_5 :
    b6r5c_03bbba_odBoxOk 33
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od33_6 :
    b6r5c_03bbba_odBoxOk 33
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od33_7 :
    b6r5c_03bbba_odBoxOk 33
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od33_8 :
    b6r5c_03bbba_odBoxOk 33
      ⟨151, 155, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od33_9 :
    b6r5c_03bbba_odBoxOk 33
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od33_10 :
    b6r5c_03bbba_odBoxOk 33
      ⟨159, 163, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od33_11 :
    b6r5c_03bbba_odBoxOk 33
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od33_12 :
    b6r5c_03bbba_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od33_13 :
    b6r5c_03bbba_odBoxOk 33
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od33_14 :
    b6r5c_03bbba_odBoxOk 33
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od33_15 :
    b6r5c_03bbba_odBoxOk 33
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od33_16 :
    b6r5c_03bbba_odBoxOk 33
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od33_17 :
    b6r5c_03bbba_odBoxOk 33
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03bbba_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 33
      48 1 34 1 b6r5c_03bbba_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od33_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od33_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od33_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od33_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od33_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbba_od34_0 :
    b6r5c_03bbba_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od34_1 :
    b6r5c_03bbba_odBoxOk 34
      ⟨142, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od34_2 :
    b6r5c_03bbba_odBoxOk 34
      ⟨143, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od34_3 :
    b6r5c_03bbba_odBoxOk 34
      ⟨145, 147, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od34_4 :
    b6r5c_03bbba_odBoxOk 34
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od34_5 :
    b6r5c_03bbba_odBoxOk 34
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od34_6 :
    b6r5c_03bbba_odBoxOk 34
      ⟨151, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od34_7 :
    b6r5c_03bbba_odBoxOk 34
      ⟨153, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od34_8 :
    b6r5c_03bbba_odBoxOk 34
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od34_9 :
    b6r5c_03bbba_odBoxOk 34
      ⟨157, 161, 4, 9, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od34_10 :
    b6r5c_03bbba_odBoxOk 34
      ⟨161, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od34_11 :
    b6r5c_03bbba_odBoxOk 34
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od34_12 :
    b6r5c_03bbba_odBoxOk 34
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od34_13 :
    b6r5c_03bbba_odBoxOk 34
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od34_14 :
    b6r5c_03bbba_odBoxOk 34
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od34_15 :
    b6r5c_03bbba_odBoxOk 34
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od34_16 :
    b6r5c_03bbba_odBoxOk 34
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od34_17 :
    b6r5c_03bbba_odBoxOk 34
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03bbba_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 34
      48 1 35 1 b6r5c_03bbba_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od34_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od34_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od34_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od34_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od34_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od34_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od34_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od34_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od34_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbba_od35_0 :
    b6r5c_03bbba_odBoxOk 35
      ⟨72, 73, 2, 12, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od35_1 :
    b6r5c_03bbba_odBoxOk 35
      ⟨146, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od35_2 :
    b6r5c_03bbba_odBoxOk 35
      ⟨147, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od35_3 :
    b6r5c_03bbba_odBoxOk 35
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od35_4 :
    b6r5c_03bbba_odBoxOk 35
      ⟨151, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od35_5 :
    b6r5c_03bbba_odBoxOk 35
      ⟨153, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od35_6 :
    b6r5c_03bbba_odBoxOk 35
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od35_7 :
    b6r5c_03bbba_odBoxOk 35
      ⟨157, 161, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od35_8 :
    b6r5c_03bbba_odBoxOk 35
      ⟨161, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od35_9 :
    b6r5c_03bbba_odBoxOk 35
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od35_10 :
    b6r5c_03bbba_odBoxOk 35
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od35_11 :
    b6r5c_03bbba_odBoxOk 35
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od35_12 :
    b6r5c_03bbba_odBoxOk 35
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od35_13 :
    b6r5c_03bbba_odBoxOk 35
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od35_14 :
    b6r5c_03bbba_odBoxOk 35
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od35_15 :
    b6r5c_03bbba_odBoxOk 35
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03bbba_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 35
      48 1 36 1 b6r5c_03bbba_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od35_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od35_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od35_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od35_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbba_od36_0 :
    b6r5c_03bbba_odBoxOk 36
      ⟨74, 75, 2, 11, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od36_1 :
    b6r5c_03bbba_odBoxOk 36
      ⟨150, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od36_2 :
    b6r5c_03bbba_odBoxOk 36
      ⟨151, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od36_3 :
    b6r5c_03bbba_odBoxOk 36
      ⟨153, 155, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od36_4 :
    b6r5c_03bbba_odBoxOk 36
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od36_5 :
    b6r5c_03bbba_odBoxOk 36
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od36_6 :
    b6r5c_03bbba_odBoxOk 36
      ⟨159, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od36_7 :
    b6r5c_03bbba_odBoxOk 36
      ⟨161, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od36_8 :
    b6r5c_03bbba_odBoxOk 36
      ⟨163, 167, 4, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od36_9 :
    b6r5c_03bbba_odBoxOk 36
      ⟨167, 171, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od36_10 :
    b6r5c_03bbba_odBoxOk 36
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od36_11 :
    b6r5c_03bbba_odBoxOk 36
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od36_12 :
    b6r5c_03bbba_odBoxOk 36
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od36_13 :
    b6r5c_03bbba_odBoxOk 36
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od36_14 :
    b6r5c_03bbba_odBoxOk 36
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03bbba_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 36
      48 1 37 1 b6r5c_03bbba_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od36_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od36_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od36_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od36_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od36_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od36_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od36_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbba_od37_0 :
    b6r5c_03bbba_odBoxOk 37
      ⟨76, 77, 2, 10, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od37_1 :
    b6r5c_03bbba_odBoxOk 37
      ⟨154, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od37_2 :
    b6r5c_03bbba_odBoxOk 37
      ⟨155, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od37_3 :
    b6r5c_03bbba_odBoxOk 37
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od37_4 :
    b6r5c_03bbba_odBoxOk 37
      ⟨159, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od37_5 :
    b6r5c_03bbba_odBoxOk 37
      ⟨161, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od37_6 :
    b6r5c_03bbba_odBoxOk 37
      ⟨163, 167, 4, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od37_7 :
    b6r5c_03bbba_odBoxOk 37
      ⟨167, 171, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od37_8 :
    b6r5c_03bbba_odBoxOk 37
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od37_9 :
    b6r5c_03bbba_odBoxOk 37
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od37_10 :
    b6r5c_03bbba_odBoxOk 37
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od37_11 :
    b6r5c_03bbba_odBoxOk 37
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od37_12 :
    b6r5c_03bbba_odBoxOk 37
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03bbba_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 37
      48 1 38 1 b6r5c_03bbba_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od37_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od37_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od37_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbba_od38_0 :
    b6r5c_03bbba_odBoxOk 38
      ⟨78, 79, 2, 9, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od38_1 :
    b6r5c_03bbba_odBoxOk 38
      ⟨79, 80, 2, 9, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od38_2 :
    b6r5c_03bbba_odBoxOk 38
      ⟨80, 81, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od38_3 :
    b6r5c_03bbba_odBoxOk 38
      ⟨81, 82, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od38_4 :
    b6r5c_03bbba_odBoxOk 38
      ⟨82, 83, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od38_5 :
    b6r5c_03bbba_odBoxOk 38
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od38_6 :
    b6r5c_03bbba_odBoxOk 38
      ⟨84, 85, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od38_7 :
    b6r5c_03bbba_odBoxOk 38
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od38_8 :
    b6r5c_03bbba_odBoxOk 38
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od38_9 :
    b6r5c_03bbba_odBoxOk 38
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od38_10 :
    b6r5c_03bbba_odBoxOk 38
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od38_11 :
    b6r5c_03bbba_odBoxOk 38
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od38_12 :
    b6r5c_03bbba_odBoxOk 38
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03bbba_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 38
      48 1 39 1 b6r5c_03bbba_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od38_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od38_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od38_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od38_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od38_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od38_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbba_od39_0 :
    b6r5c_03bbba_odBoxOk 39
      ⟨80, 81, 2, 8, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od39_1 :
    b6r5c_03bbba_odBoxOk 39
      ⟨162, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od39_2 :
    b6r5c_03bbba_odBoxOk 39
      ⟨163, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od39_3 :
    b6r5c_03bbba_odBoxOk 39
      ⟨165, 167, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od39_4 :
    b6r5c_03bbba_odBoxOk 39
      ⟨167, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od39_5 :
    b6r5c_03bbba_odBoxOk 39
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od39_6 :
    b6r5c_03bbba_odBoxOk 39
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od39_7 :
    b6r5c_03bbba_odBoxOk 39
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od39_8 :
    b6r5c_03bbba_odBoxOk 39
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od39_9 :
    b6r5c_03bbba_odBoxOk 39
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od39_10 :
    b6r5c_03bbba_odBoxOk 39
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03bbba_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 39
      48 1 40 1 b6r5c_03bbba_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od39_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od39_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od39_10 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
