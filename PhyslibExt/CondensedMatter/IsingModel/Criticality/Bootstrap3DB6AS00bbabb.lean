/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbOdd11

/-!
# Mixed Odd (Final) for `[0.518312,0.5184]x[1.392125,1.39225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [21..46]` for `b6as_00bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6as_00bbabb_od21_0 :
    b6as_00bbabb_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_1 :
    b6as_00bbabb_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_2 :
    b6as_00bbabb_odBoxOk 21
      ⟨91, 93, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_3 :
    b6as_00bbabb_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_4 :
    b6as_00bbabb_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_5 :
    b6as_00bbabb_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_6 :
    b6as_00bbabb_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_7 :
    b6as_00bbabb_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_8 :
    b6as_00bbabb_odBoxOk 21
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_9 :
    b6as_00bbabb_odBoxOk 21
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_10 :
    b6as_00bbabb_odBoxOk 21
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_11 :
    b6as_00bbabb_odBoxOk 21
      ⟨109, 113, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_12 :
    b6as_00bbabb_odBoxOk 21
      ⟨113, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_13 :
    b6as_00bbabb_odBoxOk 21
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_14 :
    b6as_00bbabb_odBoxOk 21
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_15 :
    b6as_00bbabb_odBoxOk 21
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_16 :
    b6as_00bbabb_odBoxOk 21
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_17 :
    b6as_00bbabb_odBoxOk 21
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_18 :
    b6as_00bbabb_odBoxOk 21
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_19 :
    b6as_00bbabb_odBoxOk 21
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_20 :
    b6as_00bbabb_odBoxOk 21
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_21 :
    b6as_00bbabb_odBoxOk 21
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_22 :
    b6as_00bbabb_odBoxOk 21
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_23 :
    b6as_00bbabb_odBoxOk 21
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_24 :
    b6as_00bbabb_odBoxOk 21
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_25 :
    b6as_00bbabb_odBoxOk 21
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_26 :
    b6as_00bbabb_odBoxOk 21
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_27 :
    b6as_00bbabb_odBoxOk 21
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_28 :
    b6as_00bbabb_odBoxOk 21
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_29 :
    b6as_00bbabb_odBoxOk 21
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 21
      48 1 22 1 b6as_00bbabb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od21_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od22_0 :
    b6as_00bbabb_odBoxOk 22
      ⟨46, 47, 2, 25, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_1 :
    b6as_00bbabb_odBoxOk 22
      ⟨94, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_2 :
    b6as_00bbabb_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_3 :
    b6as_00bbabb_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_4 :
    b6as_00bbabb_odBoxOk 22
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_5 :
    b6as_00bbabb_odBoxOk 22
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_6 :
    b6as_00bbabb_odBoxOk 22
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_7 :
    b6as_00bbabb_odBoxOk 22
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_8 :
    b6as_00bbabb_odBoxOk 22
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_9 :
    b6as_00bbabb_odBoxOk 22
      ⟨109, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_10 :
    b6as_00bbabb_odBoxOk 22
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_11 :
    b6as_00bbabb_odBoxOk 22
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_12 :
    b6as_00bbabb_odBoxOk 22
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_13 :
    b6as_00bbabb_odBoxOk 22
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_14 :
    b6as_00bbabb_odBoxOk 22
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_15 :
    b6as_00bbabb_odBoxOk 22
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_16 :
    b6as_00bbabb_odBoxOk 22
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_17 :
    b6as_00bbabb_odBoxOk 22
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_18 :
    b6as_00bbabb_odBoxOk 22
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_19 :
    b6as_00bbabb_odBoxOk 22
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_20 :
    b6as_00bbabb_odBoxOk 22
      ⟨153, 161, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_21 :
    b6as_00bbabb_odBoxOk 22
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_22 :
    b6as_00bbabb_odBoxOk 22
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_23 :
    b6as_00bbabb_odBoxOk 22
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_24 :
    b6as_00bbabb_odBoxOk 22
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 22
      48 1 23 1 b6as_00bbabb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od22_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od23_0 :
    b6as_00bbabb_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_1 :
    b6as_00bbabb_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_2 :
    b6as_00bbabb_odBoxOk 23
      ⟨99, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_3 :
    b6as_00bbabb_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_4 :
    b6as_00bbabb_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_5 :
    b6as_00bbabb_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_6 :
    b6as_00bbabb_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_7 :
    b6as_00bbabb_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_8 :
    b6as_00bbabb_odBoxOk 23
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_9 :
    b6as_00bbabb_odBoxOk 23
      ⟨113, 117, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_10 :
    b6as_00bbabb_odBoxOk 23
      ⟨117, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_11 :
    b6as_00bbabb_odBoxOk 23
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_12 :
    b6as_00bbabb_odBoxOk 23
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_13 :
    b6as_00bbabb_odBoxOk 23
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_14 :
    b6as_00bbabb_odBoxOk 23
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_15 :
    b6as_00bbabb_odBoxOk 23
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_16 :
    b6as_00bbabb_odBoxOk 23
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_17 :
    b6as_00bbabb_odBoxOk 23
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_18 :
    b6as_00bbabb_odBoxOk 23
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_19 :
    b6as_00bbabb_odBoxOk 23
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_20 :
    b6as_00bbabb_odBoxOk 23
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_21 :
    b6as_00bbabb_odBoxOk 23
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_22 :
    b6as_00bbabb_odBoxOk 23
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_23 :
    b6as_00bbabb_odBoxOk 23
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_24 :
    b6as_00bbabb_odBoxOk 23
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_25 :
    b6as_00bbabb_odBoxOk 23
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_26 :
    b6as_00bbabb_odBoxOk 23
      ⟨181, 189, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_27 :
    b6as_00bbabb_odBoxOk 23
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 23
      48 1 24 1 b6as_00bbabb_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od23_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od24_0 :
    b6as_00bbabb_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_1 :
    b6as_00bbabb_odBoxOk 24
      ⟨51, 52, 2, 23, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_2 :
    b6as_00bbabb_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_3 :
    b6as_00bbabb_odBoxOk 24
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_4 :
    b6as_00bbabb_odBoxOk 24
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_5 :
    b6as_00bbabb_odBoxOk 24
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_6 :
    b6as_00bbabb_odBoxOk 24
      ⟨28, 29, 1, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_7 :
    b6as_00bbabb_odBoxOk 24
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_8 :
    b6as_00bbabb_odBoxOk 24
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_9 :
    b6as_00bbabb_odBoxOk 24
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_10 :
    b6as_00bbabb_odBoxOk 24
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_11 :
    b6as_00bbabb_odBoxOk 24
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_12 :
    b6as_00bbabb_odBoxOk 24
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_13 :
    b6as_00bbabb_odBoxOk 24
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_14 :
    b6as_00bbabb_odBoxOk 24
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_15 :
    b6as_00bbabb_odBoxOk 24
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_16 :
    b6as_00bbabb_odBoxOk 24
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_17 :
    b6as_00bbabb_odBoxOk 24
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_18 :
    b6as_00bbabb_odBoxOk 24
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_19 :
    b6as_00bbabb_odBoxOk 24
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_20 :
    b6as_00bbabb_odBoxOk 24
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_21 :
    b6as_00bbabb_odBoxOk 24
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 24
      48 1 25 1 b6as_00bbabb_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od24_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od25_0 :
    b6as_00bbabb_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_1 :
    b6as_00bbabb_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_2 :
    b6as_00bbabb_odBoxOk 25
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_3 :
    b6as_00bbabb_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_4 :
    b6as_00bbabb_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_5 :
    b6as_00bbabb_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_6 :
    b6as_00bbabb_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_7 :
    b6as_00bbabb_odBoxOk 25
      ⟨117, 121, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_8 :
    b6as_00bbabb_odBoxOk 25
      ⟨121, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_9 :
    b6as_00bbabb_odBoxOk 25
      ⟨125, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_10 :
    b6as_00bbabb_odBoxOk 25
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_11 :
    b6as_00bbabb_odBoxOk 25
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_12 :
    b6as_00bbabb_odBoxOk 25
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_13 :
    b6as_00bbabb_odBoxOk 25
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_14 :
    b6as_00bbabb_odBoxOk 25
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_15 :
    b6as_00bbabb_odBoxOk 25
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_16 :
    b6as_00bbabb_odBoxOk 25
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_17 :
    b6as_00bbabb_odBoxOk 25
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_18 :
    b6as_00bbabb_odBoxOk 25
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_19 :
    b6as_00bbabb_odBoxOk 25
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_20 :
    b6as_00bbabb_odBoxOk 25
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_21 :
    b6as_00bbabb_odBoxOk 25
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_22 :
    b6as_00bbabb_odBoxOk 25
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_23 :
    b6as_00bbabb_odBoxOk 25
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_24 :
    b6as_00bbabb_odBoxOk 25
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 25
      48 1 26 1 b6as_00bbabb_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od25_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od26_0 :
    b6as_00bbabb_odBoxOk 26
      ⟨54, 55, 2, 21, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od26_1 :
    b6as_00bbabb_odBoxOk 26
      ⟨55, 56, 2, 21, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od26_2 :
    b6as_00bbabb_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od26_3 :
    b6as_00bbabb_odBoxOk 26
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od26_4 :
    b6as_00bbabb_odBoxOk 26
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od26_5 :
    b6as_00bbabb_odBoxOk 26
      ⟨59, 61, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od26_6 :
    b6as_00bbabb_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od26_7 :
    b6as_00bbabb_odBoxOk 26
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od26_8 :
    b6as_00bbabb_odBoxOk 26
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od26_9 :
    b6as_00bbabb_odBoxOk 26
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od26_10 :
    b6as_00bbabb_odBoxOk 26
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od26_11 :
    b6as_00bbabb_odBoxOk 26
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od26_12 :
    b6as_00bbabb_odBoxOk 26
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od26_13 :
    b6as_00bbabb_odBoxOk 26
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od26_14 :
    b6as_00bbabb_odBoxOk 26
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od26_15 :
    b6as_00bbabb_odBoxOk 26
      ⟨79, 83, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od26_16 :
    b6as_00bbabb_odBoxOk 26
      ⟨83, 87, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od26_17 :
    b6as_00bbabb_odBoxOk 26
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od26_18 :
    b6as_00bbabb_odBoxOk 26
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 26
      48 1 27 1 b6as_00bbabb_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od26_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od27_0 :
    b6as_00bbabb_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_1 :
    b6as_00bbabb_odBoxOk 27
      ⟨114, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_2 :
    b6as_00bbabb_odBoxOk 27
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_3 :
    b6as_00bbabb_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_4 :
    b6as_00bbabb_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_5 :
    b6as_00bbabb_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_6 :
    b6as_00bbabb_odBoxOk 27
      ⟨123, 127, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_7 :
    b6as_00bbabb_odBoxOk 27
      ⟨127, 131, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_8 :
    b6as_00bbabb_odBoxOk 27
      ⟨131, 135, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_9 :
    b6as_00bbabb_odBoxOk 27
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_10 :
    b6as_00bbabb_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_11 :
    b6as_00bbabb_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_12 :
    b6as_00bbabb_odBoxOk 27
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_13 :
    b6as_00bbabb_odBoxOk 27
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_14 :
    b6as_00bbabb_odBoxOk 27
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_15 :
    b6as_00bbabb_odBoxOk 27
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_16 :
    b6as_00bbabb_odBoxOk 27
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_17 :
    b6as_00bbabb_odBoxOk 27
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_18 :
    b6as_00bbabb_odBoxOk 27
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_19 :
    b6as_00bbabb_odBoxOk 27
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_20 :
    b6as_00bbabb_odBoxOk 27
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_21 :
    b6as_00bbabb_odBoxOk 27
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_22 :
    b6as_00bbabb_odBoxOk 27
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 27
      48 1 28 1 b6as_00bbabb_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od27_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od28_0 :
    b6as_00bbabb_odBoxOk 28
      ⟨58, 59, 2, 19, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od28_1 :
    b6as_00bbabb_odBoxOk 28
      ⟨59, 60, 2, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od28_2 :
    b6as_00bbabb_odBoxOk 28
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od28_3 :
    b6as_00bbabb_odBoxOk 28
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od28_4 :
    b6as_00bbabb_odBoxOk 28
      ⟨31, 32, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od28_5 :
    b6as_00bbabb_odBoxOk 28
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od28_6 :
    b6as_00bbabb_odBoxOk 28
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od28_7 :
    b6as_00bbabb_odBoxOk 28
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od28_8 :
    b6as_00bbabb_odBoxOk 28
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od28_9 :
    b6as_00bbabb_odBoxOk 28
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od28_10 :
    b6as_00bbabb_odBoxOk 28
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od28_11 :
    b6as_00bbabb_odBoxOk 28
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od28_12 :
    b6as_00bbabb_odBoxOk 28
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od28_13 :
    b6as_00bbabb_odBoxOk 28
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od28_14 :
    b6as_00bbabb_odBoxOk 28
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od28_15 :
    b6as_00bbabb_odBoxOk 28
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od28_16 :
    b6as_00bbabb_odBoxOk 28
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 28
      48 1 29 1 b6as_00bbabb_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od28_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od28_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od28_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od29_0 :
    b6as_00bbabb_odBoxOk 29
      ⟨60, 61, 2, 18, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_1 :
    b6as_00bbabb_odBoxOk 29
      ⟨122, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_2 :
    b6as_00bbabb_odBoxOk 29
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_3 :
    b6as_00bbabb_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_4 :
    b6as_00bbabb_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_5 :
    b6as_00bbabb_odBoxOk 29
      ⟨129, 133, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_6 :
    b6as_00bbabb_odBoxOk 29
      ⟨133, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_7 :
    b6as_00bbabb_odBoxOk 29
      ⟨137, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_8 :
    b6as_00bbabb_odBoxOk 29
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_9 :
    b6as_00bbabb_odBoxOk 29
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_10 :
    b6as_00bbabb_odBoxOk 29
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_11 :
    b6as_00bbabb_odBoxOk 29
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_12 :
    b6as_00bbabb_odBoxOk 29
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_13 :
    b6as_00bbabb_odBoxOk 29
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_14 :
    b6as_00bbabb_odBoxOk 29
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_15 :
    b6as_00bbabb_odBoxOk 29
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_16 :
    b6as_00bbabb_odBoxOk 29
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_17 :
    b6as_00bbabb_odBoxOk 29
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_18 :
    b6as_00bbabb_odBoxOk 29
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_19 :
    b6as_00bbabb_odBoxOk 29
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 29
      48 1 30 1 b6as_00bbabb_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od29_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od30_0 :
    b6as_00bbabb_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od30_1 :
    b6as_00bbabb_odBoxOk 30
      ⟨63, 64, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od30_2 :
    b6as_00bbabb_odBoxOk 30
      ⟨64, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od30_3 :
    b6as_00bbabb_odBoxOk 30
      ⟨65, 67, 2, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od30_4 :
    b6as_00bbabb_odBoxOk 30
      ⟨67, 69, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od30_5 :
    b6as_00bbabb_odBoxOk 30
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od30_6 :
    b6as_00bbabb_odBoxOk 30
      ⟨71, 73, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od30_7 :
    b6as_00bbabb_odBoxOk 30
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od30_8 :
    b6as_00bbabb_odBoxOk 30
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od30_9 :
    b6as_00bbabb_odBoxOk 30
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od30_10 :
    b6as_00bbabb_odBoxOk 30
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od30_11 :
    b6as_00bbabb_odBoxOk 30
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od30_12 :
    b6as_00bbabb_odBoxOk 30
      ⟨83, 87, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od30_13 :
    b6as_00bbabb_odBoxOk 30
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od30_14 :
    b6as_00bbabb_odBoxOk 30
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od30_15 :
    b6as_00bbabb_odBoxOk 30
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 30
      48 1 31 1 b6as_00bbabb_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od30_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od30_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od30_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od30_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od31_0 :
    b6as_00bbabb_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od31_1 :
    b6as_00bbabb_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od31_2 :
    b6as_00bbabb_odBoxOk 31
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od31_3 :
    b6as_00bbabb_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od31_4 :
    b6as_00bbabb_odBoxOk 31
      ⟨135, 139, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od31_5 :
    b6as_00bbabb_odBoxOk 31
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od31_6 :
    b6as_00bbabb_odBoxOk 31
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od31_7 :
    b6as_00bbabb_odBoxOk 31
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od31_8 :
    b6as_00bbabb_odBoxOk 31
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od31_9 :
    b6as_00bbabb_odBoxOk 31
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od31_10 :
    b6as_00bbabb_odBoxOk 31
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od31_11 :
    b6as_00bbabb_odBoxOk 31
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od31_12 :
    b6as_00bbabb_odBoxOk 31
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od31_13 :
    b6as_00bbabb_odBoxOk 31
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od31_14 :
    b6as_00bbabb_odBoxOk 31
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od31_15 :
    b6as_00bbabb_odBoxOk 31
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od31_16 :
    b6as_00bbabb_odBoxOk 31
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od31_17 :
    b6as_00bbabb_odBoxOk 31
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 31
      48 1 32 1 b6as_00bbabb_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od31_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od31_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od31_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od32_0 :
    b6as_00bbabb_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od32_1 :
    b6as_00bbabb_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od32_2 :
    b6as_00bbabb_odBoxOk 32
      ⟨68, 69, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od32_3 :
    b6as_00bbabb_odBoxOk 32
      ⟨69, 71, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od32_4 :
    b6as_00bbabb_odBoxOk 32
      ⟨71, 73, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od32_5 :
    b6as_00bbabb_odBoxOk 32
      ⟨73, 75, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od32_6 :
    b6as_00bbabb_odBoxOk 32
      ⟨75, 77, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od32_7 :
    b6as_00bbabb_odBoxOk 32
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od32_8 :
    b6as_00bbabb_odBoxOk 32
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od32_9 :
    b6as_00bbabb_odBoxOk 32
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od32_10 :
    b6as_00bbabb_odBoxOk 32
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od32_11 :
    b6as_00bbabb_odBoxOk 32
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od32_12 :
    b6as_00bbabb_odBoxOk 32
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od32_13 :
    b6as_00bbabb_odBoxOk 32
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 32
      48 1 33 1 b6as_00bbabb_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od32_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od32_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od32_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od33_0 :
    b6as_00bbabb_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od33_1 :
    b6as_00bbabb_odBoxOk 33
      ⟨138, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od33_2 :
    b6as_00bbabb_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od33_3 :
    b6as_00bbabb_odBoxOk 33
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od33_4 :
    b6as_00bbabb_odBoxOk 33
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od33_5 :
    b6as_00bbabb_odBoxOk 33
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od33_6 :
    b6as_00bbabb_odBoxOk 33
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od33_7 :
    b6as_00bbabb_odBoxOk 33
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od33_8 :
    b6as_00bbabb_odBoxOk 33
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od33_9 :
    b6as_00bbabb_odBoxOk 33
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od33_10 :
    b6as_00bbabb_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od33_11 :
    b6as_00bbabb_odBoxOk 33
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od33_12 :
    b6as_00bbabb_odBoxOk 33
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od33_13 :
    b6as_00bbabb_odBoxOk 33
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od33_14 :
    b6as_00bbabb_odBoxOk 33
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od33_15 :
    b6as_00bbabb_odBoxOk 33
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 33
      48 1 34 1 b6as_00bbabb_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od33_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od33_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od33_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od34_0 :
    b6as_00bbabb_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od34_1 :
    b6as_00bbabb_odBoxOk 34
      ⟨71, 72, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od34_2 :
    b6as_00bbabb_odBoxOk 34
      ⟨36, 37, 1, 12, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od34_3 :
    b6as_00bbabb_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od34_4 :
    b6as_00bbabb_odBoxOk 34
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od34_5 :
    b6as_00bbabb_odBoxOk 34
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od34_6 :
    b6as_00bbabb_odBoxOk 34
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od34_7 :
    b6as_00bbabb_odBoxOk 34
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od34_8 :
    b6as_00bbabb_odBoxOk 34
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od34_9 :
    b6as_00bbabb_odBoxOk 34
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od34_10 :
    b6as_00bbabb_odBoxOk 34
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od34_11 :
    b6as_00bbabb_odBoxOk 34
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 34
      48 1 35 1 b6as_00bbabb_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od34_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od34_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od34_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od35_0 :
    b6as_00bbabb_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od35_1 :
    b6as_00bbabb_odBoxOk 35
      ⟨146, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od35_2 :
    b6as_00bbabb_odBoxOk 35
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od35_3 :
    b6as_00bbabb_odBoxOk 35
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od35_4 :
    b6as_00bbabb_odBoxOk 35
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od35_5 :
    b6as_00bbabb_odBoxOk 35
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od35_6 :
    b6as_00bbabb_odBoxOk 35
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od35_7 :
    b6as_00bbabb_odBoxOk 35
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od35_8 :
    b6as_00bbabb_odBoxOk 35
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od35_9 :
    b6as_00bbabb_odBoxOk 35
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od35_10 :
    b6as_00bbabb_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od35_11 :
    b6as_00bbabb_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od35_12 :
    b6as_00bbabb_odBoxOk 35
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od35_13 :
    b6as_00bbabb_odBoxOk 35
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 35
      48 1 36 1 b6as_00bbabb_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od35_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od35_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od36_0 :
    b6as_00bbabb_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od36_1 :
    b6as_00bbabb_odBoxOk 36
      ⟨75, 76, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od36_2 :
    b6as_00bbabb_odBoxOk 36
      ⟨38, 39, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od36_3 :
    b6as_00bbabb_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od36_4 :
    b6as_00bbabb_odBoxOk 36
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od36_5 :
    b6as_00bbabb_odBoxOk 36
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od36_6 :
    b6as_00bbabb_odBoxOk 36
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od36_7 :
    b6as_00bbabb_odBoxOk 36
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od36_8 :
    b6as_00bbabb_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od36_9 :
    b6as_00bbabb_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 36
      48 1 37 1 b6as_00bbabb_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od36_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od36_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od37_0 :
    b6as_00bbabb_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od37_1 :
    b6as_00bbabb_odBoxOk 37
      ⟨154, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od37_2 :
    b6as_00bbabb_odBoxOk 37
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od37_3 :
    b6as_00bbabb_odBoxOk 37
      ⟨157, 161, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od37_4 :
    b6as_00bbabb_odBoxOk 37
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od37_5 :
    b6as_00bbabb_odBoxOk 37
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od37_6 :
    b6as_00bbabb_odBoxOk 37
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od37_7 :
    b6as_00bbabb_odBoxOk 37
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od37_8 :
    b6as_00bbabb_odBoxOk 37
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od37_9 :
    b6as_00bbabb_odBoxOk 37
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od37_10 :
    b6as_00bbabb_odBoxOk 37
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od37_11 :
    b6as_00bbabb_odBoxOk 37
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 37
      48 1 38 1 b6as_00bbabb_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od37_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od37_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od38_0 :
    b6as_00bbabb_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od38_1 :
    b6as_00bbabb_odBoxOk 38
      ⟨79, 80, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od38_2 :
    b6as_00bbabb_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od38_3 :
    b6as_00bbabb_odBoxOk 38
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od38_4 :
    b6as_00bbabb_odBoxOk 38
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od38_5 :
    b6as_00bbabb_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od38_6 :
    b6as_00bbabb_odBoxOk 38
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od38_7 :
    b6as_00bbabb_odBoxOk 38
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od38_8 :
    b6as_00bbabb_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 38
      48 1 39 1 b6as_00bbabb_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od38_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od38_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od39_0 :
    b6as_00bbabb_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od39_1 :
    b6as_00bbabb_odBoxOk 39
      ⟨162, 163, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od39_2 :
    b6as_00bbabb_odBoxOk 39
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od39_3 :
    b6as_00bbabb_odBoxOk 39
      ⟨165, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od39_4 :
    b6as_00bbabb_odBoxOk 39
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od39_5 :
    b6as_00bbabb_odBoxOk 39
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od39_6 :
    b6as_00bbabb_odBoxOk 39
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od39_7 :
    b6as_00bbabb_odBoxOk 39
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od39_8 :
    b6as_00bbabb_odBoxOk 39
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od39_9 :
    b6as_00bbabb_odBoxOk 39
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 39
      48 1 40 1 b6as_00bbabb_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od39_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od39_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od40_0 :
    b6as_00bbabb_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od40_1 :
    b6as_00bbabb_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od40_2 :
    b6as_00bbabb_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od40_3 :
    b6as_00bbabb_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od40_4 :
    b6as_00bbabb_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od40_5 :
    b6as_00bbabb_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od40_6 :
    b6as_00bbabb_odBoxOk 40
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od40_7 :
    b6as_00bbabb_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 40
      48 1 41 1 b6as_00bbabb_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od40_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od40_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od41_0 :
    b6as_00bbabb_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od41_1 :
    b6as_00bbabb_odBoxOk 41
      ⟨170, 171, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od41_2 :
    b6as_00bbabb_odBoxOk 41
      ⟨171, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od41_3 :
    b6as_00bbabb_odBoxOk 41
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od41_4 :
    b6as_00bbabb_odBoxOk 41
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od41_5 :
    b6as_00bbabb_odBoxOk 41
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od41_6 :
    b6as_00bbabb_odBoxOk 41
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od41_7 :
    b6as_00bbabb_odBoxOk 41
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 41
      48 1 42 1 b6as_00bbabb_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od41_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od42_0 :
    b6as_00bbabb_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od42_1 :
    b6as_00bbabb_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od42_2 :
    b6as_00bbabb_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od42_3 :
    b6as_00bbabb_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od42_4 :
    b6as_00bbabb_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od42_5 :
    b6as_00bbabb_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 42
      48 1 43 1 b6as_00bbabb_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od42_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od43_0 :
    b6as_00bbabb_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od43_1 :
    b6as_00bbabb_odBoxOk 43
      ⟨178, 179, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od43_2 :
    b6as_00bbabb_odBoxOk 43
      ⟨179, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od43_3 :
    b6as_00bbabb_odBoxOk 43
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od43_4 :
    b6as_00bbabb_odBoxOk 43
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od43_5 :
    b6as_00bbabb_odBoxOk 43
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 43
      48 1 44 1 b6as_00bbabb_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od43_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od44_0 :
    b6as_00bbabb_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od44_1 :
    b6as_00bbabb_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od44_2 :
    b6as_00bbabb_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od44_3 :
    b6as_00bbabb_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 44
      48 1 45 1 b6as_00bbabb_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od45_0 :
    b6as_00bbabb_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od45_1 :
    b6as_00bbabb_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od45_2 :
    b6as_00bbabb_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 45
      48 1 46 1 b6as_00bbabb_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od46_0 :
    b6as_00bbabb_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od46_1 :
    b6as_00bbabb_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 46
      48 1 47 1 b6as_00bbabb_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000
      48 1 b6as_00bbabb_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b6as_00bbabb_od0_ok
  | 1 => exact b6as_00bbabb_od1_ok
  | 2 => exact b6as_00bbabb_od2_ok
  | 3 => exact b6as_00bbabb_od3_ok
  | 4 => exact b6as_00bbabb_od4_ok
  | 5 => exact b6as_00bbabb_od5_ok
  | 6 => exact b6as_00bbabb_od6_ok
  | 7 => exact b6as_00bbabb_od7_ok
  | 8 => exact b6as_00bbabb_od8_ok
  | 9 => exact b6as_00bbabb_od9_ok
  | 10 => exact b6as_00bbabb_od10_ok
  | 11 => exact b6as_00bbabb_od11_ok
  | 12 => exact b6as_00bbabb_od12_ok
  | 13 => exact b6as_00bbabb_od13_ok
  | 14 => exact b6as_00bbabb_od14_ok
  | 15 => exact b6as_00bbabb_od15_ok
  | 16 => exact b6as_00bbabb_od16_ok
  | 17 => exact b6as_00bbabb_od17_ok
  | 18 => exact b6as_00bbabb_od18_ok
  | 19 => exact b6as_00bbabb_od19_ok
  | 20 => exact b6as_00bbabb_od20_ok
  | 21 => exact b6as_00bbabb_od21_ok
  | 22 => exact b6as_00bbabb_od22_ok
  | 23 => exact b6as_00bbabb_od23_ok
  | 24 => exact b6as_00bbabb_od24_ok
  | 25 => exact b6as_00bbabb_od25_ok
  | 26 => exact b6as_00bbabb_od26_ok
  | 27 => exact b6as_00bbabb_od27_ok
  | 28 => exact b6as_00bbabb_od28_ok
  | 29 => exact b6as_00bbabb_od29_ok
  | 30 => exact b6as_00bbabb_od30_ok
  | 31 => exact b6as_00bbabb_od31_ok
  | 32 => exact b6as_00bbabb_od32_ok
  | 33 => exact b6as_00bbabb_od33_ok
  | 34 => exact b6as_00bbabb_od34_ok
  | 35 => exact b6as_00bbabb_od35_ok
  | 36 => exact b6as_00bbabb_od36_ok
  | 37 => exact b6as_00bbabb_od37_ok
  | 38 => exact b6as_00bbabb_od38_ok
  | 39 => exact b6as_00bbabb_od39_ok
  | 40 => exact b6as_00bbabb_od40_ok
  | 41 => exact b6as_00bbabb_od41_ok
  | 42 => exact b6as_00bbabb_od42_ok
  | 43 => exact b6as_00bbabb_od43_ok
  | 44 => exact b6as_00bbabb_od44_ok
  | 45 => exact b6as_00bbabb_od45_ok
  | 46 => exact b6as_00bbabb_od46_ok
  | _ + 47 => simp [b6as_00bbabb_oddSpins] at hℓ

theorem b6as_00bbabb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (41465 : ℝ) / 80000 ≤ ds) (hs1 : ds ≤ (41472 : ℝ) / 80000)
    (he0 : (111370 : ℝ) / 80000 ≤ de) (he1 : de ≤ (111380 : ℝ) / 80000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b6as_00bbabb_excluded_of_parts
    b6as_00bbabb_coneE_ok b6as_00bbabb_coneP_ok b6as_00bbabb_coneN_ok
    b6as_00bbabb_even_ok
    b6as_00bbabb_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
