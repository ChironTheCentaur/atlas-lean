/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaIso
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaOdd11

/-!
# Mixed Odd (Final) for `[0.5177,0.517787]x[1.399915,1.39998]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [36..46]` for `b6r7b_01aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r7b_01aa_od36_0 :
    b6r7b_01aa_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od36_1 :
    b6r7b_01aa_odBoxOk 36
      ⟨75, 76, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od36_2 :
    b6r7b_01aa_odBoxOk 36
      ⟨38, 39, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od36_3 :
    b6r7b_01aa_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od36_4 :
    b6r7b_01aa_odBoxOk 36
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od36_5 :
    b6r7b_01aa_odBoxOk 36
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od36_6 :
    b6r7b_01aa_odBoxOk 36
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od36_7 :
    b6r7b_01aa_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od36_8 :
    b6r7b_01aa_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01aa_pPos b6r7b_01aa_pNeg b6r7b_01aa_pPosCol b6r7b_01aa_pNegCol
      207080 207115 559966 559992 400000 36
      48 1 37 1 b6r7b_01aa_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od36_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r7b_01aa_od37_0 :
    b6r7b_01aa_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od37_1 :
    b6r7b_01aa_odBoxOk 37
      ⟨154, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od37_2 :
    b6r7b_01aa_odBoxOk 37
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od37_3 :
    b6r7b_01aa_odBoxOk 37
      ⟨157, 161, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od37_4 :
    b6r7b_01aa_odBoxOk 37
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od37_5 :
    b6r7b_01aa_odBoxOk 37
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od37_6 :
    b6r7b_01aa_odBoxOk 37
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od37_7 :
    b6r7b_01aa_odBoxOk 37
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od37_8 :
    b6r7b_01aa_odBoxOk 37
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od37_9 :
    b6r7b_01aa_odBoxOk 37
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od37_10 :
    b6r7b_01aa_odBoxOk 37
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01aa_pPos b6r7b_01aa_pNeg b6r7b_01aa_pPosCol b6r7b_01aa_pNegCol
      207080 207115 559966 559992 400000 37
      48 1 38 1 b6r7b_01aa_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od37_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r7b_01aa_od38_0 :
    b6r7b_01aa_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od38_1 :
    b6r7b_01aa_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od38_2 :
    b6r7b_01aa_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od38_3 :
    b6r7b_01aa_odBoxOk 38
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od38_4 :
    b6r7b_01aa_odBoxOk 38
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od38_5 :
    b6r7b_01aa_odBoxOk 38
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od38_6 :
    b6r7b_01aa_odBoxOk 38
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od38_7 :
    b6r7b_01aa_odBoxOk 38
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01aa_pPos b6r7b_01aa_pNeg b6r7b_01aa_pPosCol b6r7b_01aa_pNegCol
      207080 207115 559966 559992 400000 38
      48 1 39 1 b6r7b_01aa_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od38_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r7b_01aa_od39_0 :
    b6r7b_01aa_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od39_1 :
    b6r7b_01aa_odBoxOk 39
      ⟨162, 163, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od39_2 :
    b6r7b_01aa_odBoxOk 39
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od39_3 :
    b6r7b_01aa_odBoxOk 39
      ⟨165, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od39_4 :
    b6r7b_01aa_odBoxOk 39
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od39_5 :
    b6r7b_01aa_odBoxOk 39
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od39_6 :
    b6r7b_01aa_odBoxOk 39
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od39_7 :
    b6r7b_01aa_odBoxOk 39
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od39_8 :
    b6r7b_01aa_odBoxOk 39
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01aa_pPos b6r7b_01aa_pNeg b6r7b_01aa_pPosCol b6r7b_01aa_pNegCol
      207080 207115 559966 559992 400000 39
      48 1 40 1 b6r7b_01aa_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od39_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r7b_01aa_od40_0 :
    b6r7b_01aa_odBoxOk 40
      ⟨82, 83, 2, 7, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od40_1 :
    b6r7b_01aa_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od40_2 :
    b6r7b_01aa_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od40_3 :
    b6r7b_01aa_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od40_4 :
    b6r7b_01aa_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od40_5 :
    b6r7b_01aa_odBoxOk 40
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od40_6 :
    b6r7b_01aa_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01aa_pPos b6r7b_01aa_pNeg b6r7b_01aa_pPosCol b6r7b_01aa_pNegCol
      207080 207115 559966 559992 400000 40
      48 1 41 1 b6r7b_01aa_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od40_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r7b_01aa_od41_0 :
    b6r7b_01aa_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od41_1 :
    b6r7b_01aa_odBoxOk 41
      ⟨170, 171, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od41_2 :
    b6r7b_01aa_odBoxOk 41
      ⟨171, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od41_3 :
    b6r7b_01aa_odBoxOk 41
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od41_4 :
    b6r7b_01aa_odBoxOk 41
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od41_5 :
    b6r7b_01aa_odBoxOk 41
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od41_6 :
    b6r7b_01aa_odBoxOk 41
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od41_7 :
    b6r7b_01aa_odBoxOk 41
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01aa_pPos b6r7b_01aa_pNeg b6r7b_01aa_pPosCol b6r7b_01aa_pNegCol
      207080 207115 559966 559992 400000 41
      48 1 42 1 b6r7b_01aa_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od41_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r7b_01aa_od42_0 :
    b6r7b_01aa_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od42_1 :
    b6r7b_01aa_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od42_2 :
    b6r7b_01aa_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od42_3 :
    b6r7b_01aa_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od42_4 :
    b6r7b_01aa_odBoxOk 42
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01aa_pPos b6r7b_01aa_pNeg b6r7b_01aa_pPosCol b6r7b_01aa_pNegCol
      207080 207115 559966 559992 400000 42
      48 1 43 1 b6r7b_01aa_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od42_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r7b_01aa_od43_0 :
    b6r7b_01aa_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od43_1 :
    b6r7b_01aa_odBoxOk 43
      ⟨178, 179, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od43_2 :
    b6r7b_01aa_odBoxOk 43
      ⟨179, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od43_3 :
    b6r7b_01aa_odBoxOk 43
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od43_4 :
    b6r7b_01aa_odBoxOk 43
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od43_5 :
    b6r7b_01aa_odBoxOk 43
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01aa_pPos b6r7b_01aa_pNeg b6r7b_01aa_pPosCol b6r7b_01aa_pNegCol
      207080 207115 559966 559992 400000 43
      48 1 44 1 b6r7b_01aa_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od43_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r7b_01aa_od44_0 :
    b6r7b_01aa_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od44_1 :
    b6r7b_01aa_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od44_2 :
    b6r7b_01aa_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od44_3 :
    b6r7b_01aa_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01aa_pPos b6r7b_01aa_pNeg b6r7b_01aa_pPosCol b6r7b_01aa_pNegCol
      207080 207115 559966 559992 400000 44
      48 1 45 1 b6r7b_01aa_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r7b_01aa_od45_0 :
    b6r7b_01aa_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od45_1 :
    b6r7b_01aa_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od45_2 :
    b6r7b_01aa_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01aa_pPos b6r7b_01aa_pNeg b6r7b_01aa_pPosCol b6r7b_01aa_pNegCol
      207080 207115 559966 559992 400000 45
      48 1 46 1 b6r7b_01aa_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r7b_01aa_od46_0 :
    b6r7b_01aa_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od46_1 :
    b6r7b_01aa_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01aa_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_01aa_pPos b6r7b_01aa_pNeg b6r7b_01aa_pPosCol b6r7b_01aa_pNegCol
      207080 207115 559966 559992 400000 46
      48 1 47 1 b6r7b_01aa_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_01aa_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r7b_01aa_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      b6r7b_01aa_pPos b6r7b_01aa_pNeg b6r7b_01aa_pPosCol b6r7b_01aa_pNegCol
      207080 207115 559966 559992 400000
      48 1 b6r7b_01aa_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b6r7b_01aa_od0_ok
  | 1 => exact b6r7b_01aa_od1_ok
  | 2 => exact b6r7b_01aa_od2_ok
  | 3 => exact b6r7b_01aa_od3_ok
  | 4 => exact b6r7b_01aa_od4_ok
  | 5 => exact b6r7b_01aa_od5_ok
  | 6 => exact b6r7b_01aa_od6_ok
  | 7 => exact b6r7b_01aa_od7_ok
  | 8 => exact b6r7b_01aa_od8_ok
  | 9 => exact b6r7b_01aa_od9_ok
  | 10 => exact b6r7b_01aa_od10_ok
  | 11 => exact b6r7b_01aa_od11_ok
  | 12 => exact b6r7b_01aa_od12_ok
  | 13 => exact b6r7b_01aa_od13_ok
  | 14 => exact b6r7b_01aa_od14_ok
  | 15 => exact b6r7b_01aa_od15_ok
  | 16 => exact b6r7b_01aa_od16_ok
  | 17 => exact b6r7b_01aa_od17_ok
  | 18 => exact b6r7b_01aa_od18_ok
  | 19 => exact b6r7b_01aa_od19_ok
  | 20 => exact b6r7b_01aa_od20_ok
  | 21 => exact b6r7b_01aa_od21_ok
  | 22 => exact b6r7b_01aa_od22_ok
  | 23 => exact b6r7b_01aa_od23_ok
  | 24 => exact b6r7b_01aa_od24_ok
  | 25 => exact b6r7b_01aa_od25_ok
  | 26 => exact b6r7b_01aa_od26_ok
  | 27 => exact b6r7b_01aa_od27_ok
  | 28 => exact b6r7b_01aa_od28_ok
  | 29 => exact b6r7b_01aa_od29_ok
  | 30 => exact b6r7b_01aa_od30_ok
  | 31 => exact b6r7b_01aa_od31_ok
  | 32 => exact b6r7b_01aa_od32_ok
  | 33 => exact b6r7b_01aa_od33_ok
  | 34 => exact b6r7b_01aa_od34_ok
  | 35 => exact b6r7b_01aa_od35_ok
  | 36 => exact b6r7b_01aa_od36_ok
  | 37 => exact b6r7b_01aa_od37_ok
  | 38 => exact b6r7b_01aa_od38_ok
  | 39 => exact b6r7b_01aa_od39_ok
  | 40 => exact b6r7b_01aa_od40_ok
  | 41 => exact b6r7b_01aa_od41_ok
  | 42 => exact b6r7b_01aa_od42_ok
  | 43 => exact b6r7b_01aa_od43_ok
  | 44 => exact b6r7b_01aa_od44_ok
  | 45 => exact b6r7b_01aa_od45_ok
  | 46 => exact b6r7b_01aa_od46_ok
  | _ + 47 => simp [b6r7b_01aa_oddSpins] at hℓ

theorem b6r7b_01aa_excluded.{u, v} {ds de : ℝ}
    (hs0 : (207080 : ℝ) / 400000 ≤ ds) (hs1 : ds ≤ (207115 : ℝ) / 400000)
    (he0 : (559966 : ℝ) / 400000 ≤ de) (he1 : de ≤ (559992 : ℝ) / 400000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b6r7b_01aa_excluded_of_parts
    b6r7b_01aa_coneE_ok b6r7b_01aa_coneP_ok b6r7b_01aa_coneN_ok
    b6r7b_01aa_iso_ok
    b6r7b_01aa_even_ok
    b6r7b_01aa_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
