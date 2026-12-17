/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbbaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbbaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbbaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbbaOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbbaOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbbaOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbbaOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbbaOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbbaOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbbaOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbbaOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbbaOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbbaOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbbaOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbbaOdd12

/-!
# Mixed Odd (Final) for `[0.517656,0.5177]x[1.3993,1.39935]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [26..46]` for `b6r5c_03bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5c_03bbbba_od26_0 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨108, 109, 4, 21, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_1 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨109, 110, 4, 21, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_2 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨110, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_3 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨111, 113, 4, 21, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_4 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨113, 115, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_5 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨115, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_6 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_7 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_8 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_9 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_10 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_11 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨127, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_12 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨129, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_13 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨131, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_14 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨133, 135, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_15 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_16 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_17 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_18 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_19 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_20 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_21 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_22 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_23 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_24 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_25 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_26 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_27 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨183, 191, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_28 :
    b6r5c_03bbbba_odBoxOk 26
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 26
      48 1 27 1 b6r5c_03bbbba_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od26_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od27_0 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨56, 57, 2, 20, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_1 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_2 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨115, 117, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_3 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_4 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_5 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_6 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_7 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_8 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_9 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_10 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_11 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨133, 137, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_12 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨137, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_13 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨141, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_14 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_15 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_16 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_17 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_18 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_19 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_20 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_21 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_22 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_23 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_24 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_25 :
    b6r5c_03bbbba_odBoxOk 27
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 27
      48 1 28 1 b6r5c_03bbbba_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od27_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od28_0 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨58, 59, 2, 19, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_1 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨118, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_2 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨119, 121, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_3 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨121, 123, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_4 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_5 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_6 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_7 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_8 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_9 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_10 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨135, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_11 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨137, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_12 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨139, 143, 4, 14, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_13 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_14 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_15 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_16 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_17 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_18 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_19 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_20 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_21 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_22 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_23 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_24 :
    b6r5c_03bbbba_odBoxOk 28
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 28
      48 1 29 1 b6r5c_03bbbba_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od28_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od29_0 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨60, 61, 2, 18, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_1 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_2 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨123, 125, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_3 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨125, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_4 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_5 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_6 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_7 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_8 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_9 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_10 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨139, 143, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_11 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_12 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_13 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_14 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_15 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_16 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_17 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_18 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_19 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_20 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_21 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_22 :
    b6r5c_03bbbba_odBoxOk 29
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 29
      48 1 30 1 b6r5c_03bbbba_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od29_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od30_0 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_1 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨126, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_2 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨127, 129, 4, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_3 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨129, 131, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_4 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨131, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_5 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_6 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_7 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_8 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_9 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨141, 143, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_10 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨143, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_11 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨145, 149, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_12 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨149, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_13 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_14 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_15 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_16 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_17 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_18 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_19 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_20 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_21 :
    b6r5c_03bbbba_odBoxOk 30
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 30
      48 1 31 1 b6r5c_03bbbba_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od30_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od31_0 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨64, 65, 2, 16, 10, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_1 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨130, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_2 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨131, 133, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_3 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨133, 135, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_4 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_5 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_6 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_7 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_8 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_9 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨145, 149, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_10 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨149, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_11 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨153, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_12 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_13 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_14 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_15 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_16 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_17 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_18 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_19 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_20 :
    b6r5c_03bbbba_odBoxOk 31
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 31
      48 1 32 1 b6r5c_03bbbba_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od31_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od32_0 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_1 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨134, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_2 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨135, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_3 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨137, 139, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_4 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_5 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_6 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_7 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_8 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_9 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨149, 151, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_10 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨151, 155, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_11 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_12 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_13 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_14 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_15 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_16 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_17 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_18 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_19 :
    b6r5c_03bbbba_odBoxOk 32
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 32
      48 1 33 1 b6r5c_03bbbba_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od32_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od33_0 :
    b6r5c_03bbbba_odBoxOk 33
      ⟨68, 69, 2, 14, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od33_1 :
    b6r5c_03bbbba_odBoxOk 33
      ⟨138, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od33_2 :
    b6r5c_03bbbba_odBoxOk 33
      ⟨139, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od33_3 :
    b6r5c_03bbbba_odBoxOk 33
      ⟨141, 143, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od33_4 :
    b6r5c_03bbbba_odBoxOk 33
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od33_5 :
    b6r5c_03bbbba_odBoxOk 33
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od33_6 :
    b6r5c_03bbbba_odBoxOk 33
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od33_7 :
    b6r5c_03bbbba_odBoxOk 33
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od33_8 :
    b6r5c_03bbbba_odBoxOk 33
      ⟨151, 155, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od33_9 :
    b6r5c_03bbbba_odBoxOk 33
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od33_10 :
    b6r5c_03bbbba_odBoxOk 33
      ⟨159, 163, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od33_11 :
    b6r5c_03bbbba_odBoxOk 33
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od33_12 :
    b6r5c_03bbbba_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od33_13 :
    b6r5c_03bbbba_odBoxOk 33
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od33_14 :
    b6r5c_03bbbba_odBoxOk 33
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od33_15 :
    b6r5c_03bbbba_odBoxOk 33
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od33_16 :
    b6r5c_03bbbba_odBoxOk 33
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od33_17 :
    b6r5c_03bbbba_odBoxOk 33
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 33
      48 1 34 1 b6r5c_03bbbba_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od33_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od33_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od33_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od33_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od33_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od34_0 :
    b6r5c_03bbbba_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od34_1 :
    b6r5c_03bbbba_odBoxOk 34
      ⟨142, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od34_2 :
    b6r5c_03bbbba_odBoxOk 34
      ⟨143, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od34_3 :
    b6r5c_03bbbba_odBoxOk 34
      ⟨145, 147, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od34_4 :
    b6r5c_03bbbba_odBoxOk 34
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od34_5 :
    b6r5c_03bbbba_odBoxOk 34
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od34_6 :
    b6r5c_03bbbba_odBoxOk 34
      ⟨151, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od34_7 :
    b6r5c_03bbbba_odBoxOk 34
      ⟨153, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od34_8 :
    b6r5c_03bbbba_odBoxOk 34
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od34_9 :
    b6r5c_03bbbba_odBoxOk 34
      ⟨157, 161, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od34_10 :
    b6r5c_03bbbba_odBoxOk 34
      ⟨161, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od34_11 :
    b6r5c_03bbbba_odBoxOk 34
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od34_12 :
    b6r5c_03bbbba_odBoxOk 34
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od34_13 :
    b6r5c_03bbbba_odBoxOk 34
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od34_14 :
    b6r5c_03bbbba_odBoxOk 34
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od34_15 :
    b6r5c_03bbbba_odBoxOk 34
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od34_16 :
    b6r5c_03bbbba_odBoxOk 34
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od34_17 :
    b6r5c_03bbbba_odBoxOk 34
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 34
      48 1 35 1 b6r5c_03bbbba_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od34_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od34_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od34_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od34_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od34_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od34_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od34_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od34_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od34_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od35_0 :
    b6r5c_03bbbba_odBoxOk 35
      ⟨72, 73, 2, 12, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od35_1 :
    b6r5c_03bbbba_odBoxOk 35
      ⟨146, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od35_2 :
    b6r5c_03bbbba_odBoxOk 35
      ⟨147, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od35_3 :
    b6r5c_03bbbba_odBoxOk 35
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od35_4 :
    b6r5c_03bbbba_odBoxOk 35
      ⟨151, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od35_5 :
    b6r5c_03bbbba_odBoxOk 35
      ⟨153, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od35_6 :
    b6r5c_03bbbba_odBoxOk 35
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od35_7 :
    b6r5c_03bbbba_odBoxOk 35
      ⟨157, 161, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od35_8 :
    b6r5c_03bbbba_odBoxOk 35
      ⟨161, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od35_9 :
    b6r5c_03bbbba_odBoxOk 35
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od35_10 :
    b6r5c_03bbbba_odBoxOk 35
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od35_11 :
    b6r5c_03bbbba_odBoxOk 35
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od35_12 :
    b6r5c_03bbbba_odBoxOk 35
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od35_13 :
    b6r5c_03bbbba_odBoxOk 35
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od35_14 :
    b6r5c_03bbbba_odBoxOk 35
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od35_15 :
    b6r5c_03bbbba_odBoxOk 35
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 35
      48 1 36 1 b6r5c_03bbbba_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od35_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od35_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od35_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od35_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od36_0 :
    b6r5c_03bbbba_odBoxOk 36
      ⟨74, 75, 2, 11, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od36_1 :
    b6r5c_03bbbba_odBoxOk 36
      ⟨150, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od36_2 :
    b6r5c_03bbbba_odBoxOk 36
      ⟨151, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od36_3 :
    b6r5c_03bbbba_odBoxOk 36
      ⟨153, 155, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od36_4 :
    b6r5c_03bbbba_odBoxOk 36
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od36_5 :
    b6r5c_03bbbba_odBoxOk 36
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od36_6 :
    b6r5c_03bbbba_odBoxOk 36
      ⟨159, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od36_7 :
    b6r5c_03bbbba_odBoxOk 36
      ⟨161, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od36_8 :
    b6r5c_03bbbba_odBoxOk 36
      ⟨163, 167, 4, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od36_9 :
    b6r5c_03bbbba_odBoxOk 36
      ⟨167, 171, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od36_10 :
    b6r5c_03bbbba_odBoxOk 36
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od36_11 :
    b6r5c_03bbbba_odBoxOk 36
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od36_12 :
    b6r5c_03bbbba_odBoxOk 36
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od36_13 :
    b6r5c_03bbbba_odBoxOk 36
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od36_14 :
    b6r5c_03bbbba_odBoxOk 36
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 36
      48 1 37 1 b6r5c_03bbbba_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od36_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od36_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od36_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od36_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od36_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od36_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od36_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od37_0 :
    b6r5c_03bbbba_odBoxOk 37
      ⟨76, 77, 2, 10, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od37_1 :
    b6r5c_03bbbba_odBoxOk 37
      ⟨154, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od37_2 :
    b6r5c_03bbbba_odBoxOk 37
      ⟨155, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od37_3 :
    b6r5c_03bbbba_odBoxOk 37
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od37_4 :
    b6r5c_03bbbba_odBoxOk 37
      ⟨159, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od37_5 :
    b6r5c_03bbbba_odBoxOk 37
      ⟨161, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od37_6 :
    b6r5c_03bbbba_odBoxOk 37
      ⟨163, 167, 4, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od37_7 :
    b6r5c_03bbbba_odBoxOk 37
      ⟨167, 171, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od37_8 :
    b6r5c_03bbbba_odBoxOk 37
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od37_9 :
    b6r5c_03bbbba_odBoxOk 37
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od37_10 :
    b6r5c_03bbbba_odBoxOk 37
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od37_11 :
    b6r5c_03bbbba_odBoxOk 37
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od37_12 :
    b6r5c_03bbbba_odBoxOk 37
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 37
      48 1 38 1 b6r5c_03bbbba_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od37_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od37_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od37_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od38_0 :
    b6r5c_03bbbba_odBoxOk 38
      ⟨78, 79, 2, 9, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od38_1 :
    b6r5c_03bbbba_odBoxOk 38
      ⟨79, 80, 2, 9, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od38_2 :
    b6r5c_03bbbba_odBoxOk 38
      ⟨80, 81, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od38_3 :
    b6r5c_03bbbba_odBoxOk 38
      ⟨81, 82, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od38_4 :
    b6r5c_03bbbba_odBoxOk 38
      ⟨82, 83, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od38_5 :
    b6r5c_03bbbba_odBoxOk 38
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od38_6 :
    b6r5c_03bbbba_odBoxOk 38
      ⟨84, 85, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od38_7 :
    b6r5c_03bbbba_odBoxOk 38
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od38_8 :
    b6r5c_03bbbba_odBoxOk 38
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od38_9 :
    b6r5c_03bbbba_odBoxOk 38
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od38_10 :
    b6r5c_03bbbba_odBoxOk 38
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od38_11 :
    b6r5c_03bbbba_odBoxOk 38
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od38_12 :
    b6r5c_03bbbba_odBoxOk 38
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 38
      48 1 39 1 b6r5c_03bbbba_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od38_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od38_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od38_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od38_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od38_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od38_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od39_0 :
    b6r5c_03bbbba_odBoxOk 39
      ⟨80, 81, 2, 8, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od39_1 :
    b6r5c_03bbbba_odBoxOk 39
      ⟨162, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od39_2 :
    b6r5c_03bbbba_odBoxOk 39
      ⟨163, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od39_3 :
    b6r5c_03bbbba_odBoxOk 39
      ⟨165, 167, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od39_4 :
    b6r5c_03bbbba_odBoxOk 39
      ⟨167, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od39_5 :
    b6r5c_03bbbba_odBoxOk 39
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od39_6 :
    b6r5c_03bbbba_odBoxOk 39
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od39_7 :
    b6r5c_03bbbba_odBoxOk 39
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od39_8 :
    b6r5c_03bbbba_odBoxOk 39
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od39_9 :
    b6r5c_03bbbba_odBoxOk 39
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od39_10 :
    b6r5c_03bbbba_odBoxOk 39
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 39
      48 1 40 1 b6r5c_03bbbba_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od39_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od39_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od39_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od40_0 :
    b6r5c_03bbbba_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od40_1 :
    b6r5c_03bbbba_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od40_2 :
    b6r5c_03bbbba_odBoxOk 40
      ⟨84, 85, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od40_3 :
    b6r5c_03bbbba_odBoxOk 40
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od40_4 :
    b6r5c_03bbbba_odBoxOk 40
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od40_5 :
    b6r5c_03bbbba_odBoxOk 40
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od40_6 :
    b6r5c_03bbbba_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od40_7 :
    b6r5c_03bbbba_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od40_8 :
    b6r5c_03bbbba_odBoxOk 40
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od40_9 :
    b6r5c_03bbbba_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 40
      48 1 41 1 b6r5c_03bbbba_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od40_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od40_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od40_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od40_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od41_0 :
    b6r5c_03bbbba_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od41_1 :
    b6r5c_03bbbba_odBoxOk 41
      ⟨170, 171, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od41_2 :
    b6r5c_03bbbba_odBoxOk 41
      ⟨171, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od41_3 :
    b6r5c_03bbbba_odBoxOk 41
      ⟨173, 175, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od41_4 :
    b6r5c_03bbbba_odBoxOk 41
      ⟨175, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od41_5 :
    b6r5c_03bbbba_odBoxOk 41
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od41_6 :
    b6r5c_03bbbba_odBoxOk 41
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od41_7 :
    b6r5c_03bbbba_odBoxOk 41
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od41_8 :
    b6r5c_03bbbba_odBoxOk 41
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 41
      48 1 42 1 b6r5c_03bbbba_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od41_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od41_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od42_0 :
    b6r5c_03bbbba_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od42_1 :
    b6r5c_03bbbba_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od42_2 :
    b6r5c_03bbbba_odBoxOk 42
      ⟨88, 89, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od42_3 :
    b6r5c_03bbbba_odBoxOk 42
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od42_4 :
    b6r5c_03bbbba_odBoxOk 42
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od42_5 :
    b6r5c_03bbbba_odBoxOk 42
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od42_6 :
    b6r5c_03bbbba_odBoxOk 42
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od42_7 :
    b6r5c_03bbbba_odBoxOk 42
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 42
      48 1 43 1 b6r5c_03bbbba_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od42_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od42_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od42_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od43_0 :
    b6r5c_03bbbba_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od43_1 :
    b6r5c_03bbbba_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od43_2 :
    b6r5c_03bbbba_odBoxOk 43
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od43_3 :
    b6r5c_03bbbba_odBoxOk 43
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od43_4 :
    b6r5c_03bbbba_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od43_5 :
    b6r5c_03bbbba_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 43
      48 1 44 1 b6r5c_03bbbba_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od43_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od44_0 :
    b6r5c_03bbbba_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od44_1 :
    b6r5c_03bbbba_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od44_2 :
    b6r5c_03bbbba_odBoxOk 44
      ⟨92, 93, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od44_3 :
    b6r5c_03bbbba_odBoxOk 44
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od44_4 :
    b6r5c_03bbbba_odBoxOk 44
      ⟨94, 95, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od44_5 :
    b6r5c_03bbbba_odBoxOk 44
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 44
      48 1 45 1 b6r5c_03bbbba_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od44_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od44_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od44_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od45_0 :
    b6r5c_03bbbba_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od45_1 :
    b6r5c_03bbbba_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od45_2 :
    b6r5c_03bbbba_odBoxOk 45
      ⟨94, 95, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od45_3 :
    b6r5c_03bbbba_odBoxOk 45
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 45
      48 1 46 1 b6r5c_03bbbba_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od45_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od45_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_od46_0 :
    b6r5c_03bbbba_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od46_1 :
    b6r5c_03bbbba_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 46
      48 1 47 1 b6r5c_03bbbba_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03bbbba_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000
      48 1 b6r5c_03bbbba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b6r5c_03bbbba_od0_ok
  | 1 => exact b6r5c_03bbbba_od1_ok
  | 2 => exact b6r5c_03bbbba_od2_ok
  | 3 => exact b6r5c_03bbbba_od3_ok
  | 4 => exact b6r5c_03bbbba_od4_ok
  | 5 => exact b6r5c_03bbbba_od5_ok
  | 6 => exact b6r5c_03bbbba_od6_ok
  | 7 => exact b6r5c_03bbbba_od7_ok
  | 8 => exact b6r5c_03bbbba_od8_ok
  | 9 => exact b6r5c_03bbbba_od9_ok
  | 10 => exact b6r5c_03bbbba_od10_ok
  | 11 => exact b6r5c_03bbbba_od11_ok
  | 12 => exact b6r5c_03bbbba_od12_ok
  | 13 => exact b6r5c_03bbbba_od13_ok
  | 14 => exact b6r5c_03bbbba_od14_ok
  | 15 => exact b6r5c_03bbbba_od15_ok
  | 16 => exact b6r5c_03bbbba_od16_ok
  | 17 => exact b6r5c_03bbbba_od17_ok
  | 18 => exact b6r5c_03bbbba_od18_ok
  | 19 => exact b6r5c_03bbbba_od19_ok
  | 20 => exact b6r5c_03bbbba_od20_ok
  | 21 => exact b6r5c_03bbbba_od21_ok
  | 22 => exact b6r5c_03bbbba_od22_ok
  | 23 => exact b6r5c_03bbbba_od23_ok
  | 24 => exact b6r5c_03bbbba_od24_ok
  | 25 => exact b6r5c_03bbbba_od25_ok
  | 26 => exact b6r5c_03bbbba_od26_ok
  | 27 => exact b6r5c_03bbbba_od27_ok
  | 28 => exact b6r5c_03bbbba_od28_ok
  | 29 => exact b6r5c_03bbbba_od29_ok
  | 30 => exact b6r5c_03bbbba_od30_ok
  | 31 => exact b6r5c_03bbbba_od31_ok
  | 32 => exact b6r5c_03bbbba_od32_ok
  | 33 => exact b6r5c_03bbbba_od33_ok
  | 34 => exact b6r5c_03bbbba_od34_ok
  | 35 => exact b6r5c_03bbbba_od35_ok
  | 36 => exact b6r5c_03bbbba_od36_ok
  | 37 => exact b6r5c_03bbbba_od37_ok
  | 38 => exact b6r5c_03bbbba_od38_ok
  | 39 => exact b6r5c_03bbbba_od39_ok
  | 40 => exact b6r5c_03bbbba_od40_ok
  | 41 => exact b6r5c_03bbbba_od41_ok
  | 42 => exact b6r5c_03bbbba_od42_ok
  | 43 => exact b6r5c_03bbbba_od43_ok
  | 44 => exact b6r5c_03bbbba_od44_ok
  | 45 => exact b6r5c_03bbbba_od45_ok
  | 46 => exact b6r5c_03bbbba_od46_ok
  | _ + 47 => simp [b6r5c_03bbbba_oddSpins] at hℓ

theorem b6r5c_03bbbba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (82825 : ℝ) / 160000 ≤ ds) (hs1 : ds ≤ (82832 : ℝ) / 160000)
    (he0 : (223888 : ℝ) / 160000 ≤ de) (he1 : de ≤ (223896 : ℝ) / 160000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b6r5c_03bbbba_excluded_of_parts
    b6r5c_03bbbba_coneE_ok b6r5c_03bbbba_coneP_ok b6r5c_03bbbba_coneN_ok
    b6r5c_03bbbba_even_ok
    b6r5c_03bbbba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
