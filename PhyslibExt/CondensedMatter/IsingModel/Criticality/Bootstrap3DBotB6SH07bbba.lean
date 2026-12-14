/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbaOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbaOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbaOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbaOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbaOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbaOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbaOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbaOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbaOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbaOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbaOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbaOdd12

/-!
# Mixed Odd (Final) for `[0.517613,0.517656]x[1.397875,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [34..46]` for `b6sh_07bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_07bbba_od34_0 :
    b6sh_07bbba_odBoxOk 34
      ⟨70, 71, 2, 13, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od34_1 :
    b6sh_07bbba_odBoxOk 34
      ⟨71, 72, 2, 13, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od34_2 :
    b6sh_07bbba_odBoxOk 34
      ⟨72, 73, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od34_3 :
    b6sh_07bbba_odBoxOk 34
      ⟨73, 74, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od34_4 :
    b6sh_07bbba_odBoxOk 34
      ⟨74, 75, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od34_5 :
    b6sh_07bbba_odBoxOk 34
      ⟨75, 76, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od34_6 :
    b6sh_07bbba_odBoxOk 34
      ⟨38, 39, 1, 10, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od34_7 :
    b6sh_07bbba_odBoxOk 34
      ⟨39, 40, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od34_8 :
    b6sh_07bbba_odBoxOk 34
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od34_9 :
    b6sh_07bbba_odBoxOk 34
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od34_10 :
    b6sh_07bbba_odBoxOk 34
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od34_11 :
    b6sh_07bbba_odBoxOk 34
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od34_12 :
    b6sh_07bbba_odBoxOk 34
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od34_13 :
    b6sh_07bbba_odBoxOk 34
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od34_14 :
    b6sh_07bbba_odBoxOk 34
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od34_15 :
    b6sh_07bbba_odBoxOk 34
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 34
      48 1 35 1 b6sh_07bbba_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od34_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od34_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od34_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od34_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od34_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od34_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od34_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6sh_07bbba_od35_0 :
    b6sh_07bbba_odBoxOk 35
      ⟨72, 73, 2, 12, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od35_1 :
    b6sh_07bbba_odBoxOk 35
      ⟨73, 74, 2, 12, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od35_2 :
    b6sh_07bbba_odBoxOk 35
      ⟨74, 75, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od35_3 :
    b6sh_07bbba_odBoxOk 35
      ⟨75, 77, 2, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od35_4 :
    b6sh_07bbba_odBoxOk 35
      ⟨77, 79, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od35_5 :
    b6sh_07bbba_odBoxOk 35
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od35_6 :
    b6sh_07bbba_odBoxOk 35
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od35_7 :
    b6sh_07bbba_odBoxOk 35
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od35_8 :
    b6sh_07bbba_odBoxOk 35
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od35_9 :
    b6sh_07bbba_odBoxOk 35
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od35_10 :
    b6sh_07bbba_odBoxOk 35
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od35_11 :
    b6sh_07bbba_odBoxOk 35
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od35_12 :
    b6sh_07bbba_odBoxOk 35
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 35
      48 1 36 1 b6sh_07bbba_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od35_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6sh_07bbba_od36_0 :
    b6sh_07bbba_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od36_1 :
    b6sh_07bbba_odBoxOk 36
      ⟨75, 76, 2, 11, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od36_2 :
    b6sh_07bbba_odBoxOk 36
      ⟨76, 77, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od36_3 :
    b6sh_07bbba_odBoxOk 36
      ⟨77, 78, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od36_4 :
    b6sh_07bbba_odBoxOk 36
      ⟨78, 79, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od36_5 :
    b6sh_07bbba_odBoxOk 36
      ⟨79, 81, 2, 9, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od36_6 :
    b6sh_07bbba_odBoxOk 36
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od36_7 :
    b6sh_07bbba_odBoxOk 36
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od36_8 :
    b6sh_07bbba_odBoxOk 36
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od36_9 :
    b6sh_07bbba_odBoxOk 36
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od36_10 :
    b6sh_07bbba_odBoxOk 36
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od36_11 :
    b6sh_07bbba_odBoxOk 36
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od36_12 :
    b6sh_07bbba_odBoxOk 36
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 36
      48 1 37 1 b6sh_07bbba_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od36_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od36_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od36_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od36_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od36_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6sh_07bbba_od37_0 :
    b6sh_07bbba_odBoxOk 37
      ⟨76, 77, 2, 10, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od37_1 :
    b6sh_07bbba_odBoxOk 37
      ⟨77, 78, 2, 10, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od37_2 :
    b6sh_07bbba_odBoxOk 37
      ⟨78, 79, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od37_3 :
    b6sh_07bbba_odBoxOk 37
      ⟨79, 81, 2, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od37_4 :
    b6sh_07bbba_odBoxOk 37
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od37_5 :
    b6sh_07bbba_odBoxOk 37
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od37_6 :
    b6sh_07bbba_odBoxOk 37
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od37_7 :
    b6sh_07bbba_odBoxOk 37
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od37_8 :
    b6sh_07bbba_odBoxOk 37
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od37_9 :
    b6sh_07bbba_odBoxOk 37
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od37_10 :
    b6sh_07bbba_odBoxOk 37
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 37
      48 1 38 1 b6sh_07bbba_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od37_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6sh_07bbba_od38_0 :
    b6sh_07bbba_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od38_1 :
    b6sh_07bbba_odBoxOk 38
      ⟨79, 80, 2, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od38_2 :
    b6sh_07bbba_odBoxOk 38
      ⟨80, 81, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od38_3 :
    b6sh_07bbba_odBoxOk 38
      ⟨81, 82, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od38_4 :
    b6sh_07bbba_odBoxOk 38
      ⟨41, 42, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od38_5 :
    b6sh_07bbba_odBoxOk 38
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od38_6 :
    b6sh_07bbba_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od38_7 :
    b6sh_07bbba_odBoxOk 38
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od38_8 :
    b6sh_07bbba_odBoxOk 38
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od38_9 :
    b6sh_07bbba_odBoxOk 38
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od38_10 :
    b6sh_07bbba_odBoxOk 38
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 38
      48 1 39 1 b6sh_07bbba_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od38_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od38_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od38_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od38_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6sh_07bbba_od39_0 :
    b6sh_07bbba_odBoxOk 39
      ⟨80, 81, 2, 8, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od39_1 :
    b6sh_07bbba_odBoxOk 39
      ⟨81, 82, 2, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od39_2 :
    b6sh_07bbba_odBoxOk 39
      ⟨82, 83, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od39_3 :
    b6sh_07bbba_odBoxOk 39
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od39_4 :
    b6sh_07bbba_odBoxOk 39
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od39_5 :
    b6sh_07bbba_odBoxOk 39
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od39_6 :
    b6sh_07bbba_odBoxOk 39
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od39_7 :
    b6sh_07bbba_odBoxOk 39
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od39_8 :
    b6sh_07bbba_odBoxOk 39
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 39
      48 1 40 1 b6sh_07bbba_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od39_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6sh_07bbba_od40_0 :
    b6sh_07bbba_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od40_1 :
    b6sh_07bbba_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od40_2 :
    b6sh_07bbba_odBoxOk 40
      ⟨84, 85, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od40_3 :
    b6sh_07bbba_odBoxOk 40
      ⟨85, 86, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od40_4 :
    b6sh_07bbba_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od40_5 :
    b6sh_07bbba_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od40_6 :
    b6sh_07bbba_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od40_7 :
    b6sh_07bbba_odBoxOk 40
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od40_8 :
    b6sh_07bbba_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 40
      48 1 41 1 b6sh_07bbba_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od40_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od40_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od40_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6sh_07bbba_od41_0 :
    b6sh_07bbba_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od41_1 :
    b6sh_07bbba_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od41_2 :
    b6sh_07bbba_odBoxOk 41
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od41_3 :
    b6sh_07bbba_odBoxOk 41
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od41_4 :
    b6sh_07bbba_odBoxOk 41
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od41_5 :
    b6sh_07bbba_odBoxOk 41
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od41_6 :
    b6sh_07bbba_odBoxOk 41
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 41
      48 1 42 1 b6sh_07bbba_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od41_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6sh_07bbba_od42_0 :
    b6sh_07bbba_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od42_1 :
    b6sh_07bbba_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od42_2 :
    b6sh_07bbba_odBoxOk 42
      ⟨88, 89, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od42_3 :
    b6sh_07bbba_odBoxOk 42
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od42_4 :
    b6sh_07bbba_odBoxOk 42
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od42_5 :
    b6sh_07bbba_odBoxOk 42
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od42_6 :
    b6sh_07bbba_odBoxOk 42
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 42
      48 1 43 1 b6sh_07bbba_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od42_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od42_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6sh_07bbba_od43_0 :
    b6sh_07bbba_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od43_1 :
    b6sh_07bbba_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od43_2 :
    b6sh_07bbba_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od43_3 :
    b6sh_07bbba_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od43_4 :
    b6sh_07bbba_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 43
      48 1 44 1 b6sh_07bbba_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od43_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6sh_07bbba_od44_0 :
    b6sh_07bbba_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od44_1 :
    b6sh_07bbba_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od44_2 :
    b6sh_07bbba_odBoxOk 44
      ⟨92, 93, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od44_3 :
    b6sh_07bbba_odBoxOk 44
      ⟨93, 95, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od44_4 :
    b6sh_07bbba_odBoxOk 44
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 44
      48 1 45 1 b6sh_07bbba_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od44_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od44_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6sh_07bbba_od45_0 :
    b6sh_07bbba_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od45_1 :
    b6sh_07bbba_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od45_2 :
    b6sh_07bbba_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 45
      48 1 46 1 b6sh_07bbba_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6sh_07bbba_od46_0 :
    b6sh_07bbba_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od46_1 :
    b6sh_07bbba_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 46
      48 1 47 1 b6sh_07bbba_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6sh_07bbba_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000
      48 1 b6sh_07bbba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b6sh_07bbba_od0_ok
  | 1 => exact b6sh_07bbba_od1_ok
  | 2 => exact b6sh_07bbba_od2_ok
  | 3 => exact b6sh_07bbba_od3_ok
  | 4 => exact b6sh_07bbba_od4_ok
  | 5 => exact b6sh_07bbba_od5_ok
  | 6 => exact b6sh_07bbba_od6_ok
  | 7 => exact b6sh_07bbba_od7_ok
  | 8 => exact b6sh_07bbba_od8_ok
  | 9 => exact b6sh_07bbba_od9_ok
  | 10 => exact b6sh_07bbba_od10_ok
  | 11 => exact b6sh_07bbba_od11_ok
  | 12 => exact b6sh_07bbba_od12_ok
  | 13 => exact b6sh_07bbba_od13_ok
  | 14 => exact b6sh_07bbba_od14_ok
  | 15 => exact b6sh_07bbba_od15_ok
  | 16 => exact b6sh_07bbba_od16_ok
  | 17 => exact b6sh_07bbba_od17_ok
  | 18 => exact b6sh_07bbba_od18_ok
  | 19 => exact b6sh_07bbba_od19_ok
  | 20 => exact b6sh_07bbba_od20_ok
  | 21 => exact b6sh_07bbba_od21_ok
  | 22 => exact b6sh_07bbba_od22_ok
  | 23 => exact b6sh_07bbba_od23_ok
  | 24 => exact b6sh_07bbba_od24_ok
  | 25 => exact b6sh_07bbba_od25_ok
  | 26 => exact b6sh_07bbba_od26_ok
  | 27 => exact b6sh_07bbba_od27_ok
  | 28 => exact b6sh_07bbba_od28_ok
  | 29 => exact b6sh_07bbba_od29_ok
  | 30 => exact b6sh_07bbba_od30_ok
  | 31 => exact b6sh_07bbba_od31_ok
  | 32 => exact b6sh_07bbba_od32_ok
  | 33 => exact b6sh_07bbba_od33_ok
  | 34 => exact b6sh_07bbba_od34_ok
  | 35 => exact b6sh_07bbba_od35_ok
  | 36 => exact b6sh_07bbba_od36_ok
  | 37 => exact b6sh_07bbba_od37_ok
  | 38 => exact b6sh_07bbba_od38_ok
  | 39 => exact b6sh_07bbba_od39_ok
  | 40 => exact b6sh_07bbba_od40_ok
  | 41 => exact b6sh_07bbba_od41_ok
  | 42 => exact b6sh_07bbba_od42_ok
  | 43 => exact b6sh_07bbba_od43_ok
  | 44 => exact b6sh_07bbba_od44_ok
  | 45 => exact b6sh_07bbba_od45_ok
  | 46 => exact b6sh_07bbba_od46_ok
  | _ + 47 => simp [b6sh_07bbba_oddSpins] at hℓ

theorem b6sh_07bbba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (82818 : ℝ) / 160000 ≤ ds) (hs1 : ds ≤ (82825 : ℝ) / 160000)
    (he0 : (223660 : ℝ) / 160000 ≤ de) (he1 : de ≤ (223680 : ℝ) / 160000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b6sh_07bbba_excluded_of_parts
    b6sh_07bbba_coneE_ok b6sh_07bbba_coneP_ok b6sh_07bbba_coneN_ok
    b6sh_07bbba_even_ok
    b6sh_07bbba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
