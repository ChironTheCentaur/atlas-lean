/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbabaCore

/-!
# Mixed Odd Chunk 9 for `[0.517,0.51735]x[1.31925,1.32]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..10]` for `b3b_09bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09bbaba_od9_0 :
    b3b_09bbaba_odBoxOk 9
      ⟨80, 81, 8, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_1 :
    b3b_09bbaba_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_2 :
    b3b_09bbaba_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_3 :
    b3b_09bbaba_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_4 :
    b3b_09bbaba_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_5 :
    b3b_09bbaba_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_6 :
    b3b_09bbaba_odBoxOk 9
      ⟨167, 168, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_7 :
    b3b_09bbaba_odBoxOk 9
      ⟨168, 169, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_8 :
    b3b_09bbaba_odBoxOk 9
      ⟨169, 170, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_9 :
    b3b_09bbaba_odBoxOk 9
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_10 :
    b3b_09bbaba_odBoxOk 9
      ⟨171, 172, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_11 :
    b3b_09bbaba_odBoxOk 9
      ⟨86, 87, 8, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_12 :
    b3b_09bbaba_odBoxOk 9
      ⟨87, 88, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_13 :
    b3b_09bbaba_odBoxOk 9
      ⟨88, 89, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_14 :
    b3b_09bbaba_odBoxOk 9
      ⟨89, 90, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_15 :
    b3b_09bbaba_odBoxOk 9
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_16 :
    b3b_09bbaba_odBoxOk 9
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_17 :
    b3b_09bbaba_odBoxOk 9
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_18 :
    b3b_09bbaba_odBoxOk 9
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_19 :
    b3b_09bbaba_odBoxOk 9
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_20 :
    b3b_09bbaba_odBoxOk 9
      ⟨95, 97, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_21 :
    b3b_09bbaba_odBoxOk 9
      ⟨97, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_22 :
    b3b_09bbaba_odBoxOk 9
      ⟨99, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_23 :
    b3b_09bbaba_odBoxOk 9
      ⟨101, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_24 :
    b3b_09bbaba_odBoxOk 9
      ⟨103, 105, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_25 :
    b3b_09bbaba_odBoxOk 9
      ⟨105, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_26 :
    b3b_09bbaba_odBoxOk 9
      ⟨107, 109, 8, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_27 :
    b3b_09bbaba_odBoxOk 9
      ⟨109, 111, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_28 :
    b3b_09bbaba_odBoxOk 9
      ⟨111, 113, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_29 :
    b3b_09bbaba_odBoxOk 9
      ⟨113, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_30 :
    b3b_09bbaba_odBoxOk 9
      ⟨117, 121, 8, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_31 :
    b3b_09bbaba_odBoxOk 9
      ⟨121, 125, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_32 :
    b3b_09bbaba_odBoxOk 9
      ⟨125, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_33 :
    b3b_09bbaba_odBoxOk 9
      ⟨129, 133, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_34 :
    b3b_09bbaba_odBoxOk 9
      ⟨133, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_35 :
    b3b_09bbaba_odBoxOk 9
      ⟨137, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_36 :
    b3b_09bbaba_odBoxOk 9
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_37 :
    b3b_09bbaba_odBoxOk 9
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_38 :
    b3b_09bbaba_odBoxOk 9
      ⟨149, 157, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_39 :
    b3b_09bbaba_odBoxOk 9
      ⟨157, 165, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_40 :
    b3b_09bbaba_odBoxOk 9
      ⟨165, 173, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_41 :
    b3b_09bbaba_odBoxOk 9
      ⟨173, 181, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_42 :
    b3b_09bbaba_odBoxOk 9
      ⟨181, 189, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_43 :
    b3b_09bbaba_odBoxOk 9
      ⟨189, 197, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_44 :
    b3b_09bbaba_odBoxOk 9
      ⟨197, 205, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_45 :
    b3b_09bbaba_odBoxOk 9
      ⟨205, 213, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_46 :
    b3b_09bbaba_odBoxOk 9
      ⟨213, 221, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_47 :
    b3b_09bbaba_odBoxOk 9
      ⟨221, 237, 8, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_48 :
    b3b_09bbaba_odBoxOk 9
      ⟨237, 253, 8, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_49 :
    b3b_09bbaba_odBoxOk 9
      ⟨253, 269, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_50 :
    b3b_09bbaba_odBoxOk 9
      ⟨269, 285, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_51 :
    b3b_09bbaba_odBoxOk 9
      ⟨285, 301, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_52 :
    b3b_09bbaba_odBoxOk 9
      ⟨301, 317, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_53 :
    b3b_09bbaba_odBoxOk 9
      ⟨317, 333, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_54 :
    b3b_09bbaba_odBoxOk 9
      ⟨333, 349, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_55 :
    b3b_09bbaba_odBoxOk 9
      ⟨349, 365, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od9_56 :
    b3b_09bbaba_odBoxOk 9
      ⟨365, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbaba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 9
      48 1 10 1 b3b_09bbaba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od9_56 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3b_09bbaba_od10_0 :
    b3b_09bbaba_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_1 :
    b3b_09bbaba_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_2 :
    b3b_09bbaba_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_3 :
    b3b_09bbaba_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_4 :
    b3b_09bbaba_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_5 :
    b3b_09bbaba_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_6 :
    b3b_09bbaba_odBoxOk 10
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_7 :
    b3b_09bbaba_odBoxOk 10
      ⟨95, 96, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_8 :
    b3b_09bbaba_odBoxOk 10
      ⟨48, 49, 4, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_9 :
    b3b_09bbaba_odBoxOk 10
      ⟨49, 50, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_10 :
    b3b_09bbaba_odBoxOk 10
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_11 :
    b3b_09bbaba_odBoxOk 10
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_12 :
    b3b_09bbaba_odBoxOk 10
      ⟨52, 53, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_13 :
    b3b_09bbaba_odBoxOk 10
      ⟨53, 54, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_14 :
    b3b_09bbaba_odBoxOk 10
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_15 :
    b3b_09bbaba_odBoxOk 10
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_16 :
    b3b_09bbaba_odBoxOk 10
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_17 :
    b3b_09bbaba_odBoxOk 10
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_18 :
    b3b_09bbaba_odBoxOk 10
      ⟨58, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_19 :
    b3b_09bbaba_odBoxOk 10
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_20 :
    b3b_09bbaba_odBoxOk 10
      ⟨60, 61, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_21 :
    b3b_09bbaba_odBoxOk 10
      ⟨61, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_22 :
    b3b_09bbaba_odBoxOk 10
      ⟨63, 65, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_23 :
    b3b_09bbaba_odBoxOk 10
      ⟨65, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_24 :
    b3b_09bbaba_odBoxOk 10
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_25 :
    b3b_09bbaba_odBoxOk 10
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_26 :
    b3b_09bbaba_odBoxOk 10
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_27 :
    b3b_09bbaba_odBoxOk 10
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_28 :
    b3b_09bbaba_odBoxOk 10
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_29 :
    b3b_09bbaba_odBoxOk 10
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_30 :
    b3b_09bbaba_odBoxOk 10
      ⟨79, 83, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_31 :
    b3b_09bbaba_odBoxOk 10
      ⟨83, 87, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_32 :
    b3b_09bbaba_odBoxOk 10
      ⟨87, 91, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_33 :
    b3b_09bbaba_odBoxOk 10
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_34 :
    b3b_09bbaba_odBoxOk 10
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_35 :
    b3b_09bbaba_odBoxOk 10
      ⟨99, 103, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_36 :
    b3b_09bbaba_odBoxOk 10
      ⟨103, 107, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_37 :
    b3b_09bbaba_odBoxOk 10
      ⟨107, 111, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_38 :
    b3b_09bbaba_odBoxOk 10
      ⟨111, 119, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_39 :
    b3b_09bbaba_odBoxOk 10
      ⟨119, 127, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_40 :
    b3b_09bbaba_odBoxOk 10
      ⟨127, 135, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_41 :
    b3b_09bbaba_odBoxOk 10
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_42 :
    b3b_09bbaba_odBoxOk 10
      ⟨143, 151, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_43 :
    b3b_09bbaba_odBoxOk 10
      ⟨151, 159, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_44 :
    b3b_09bbaba_odBoxOk 10
      ⟨159, 167, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_45 :
    b3b_09bbaba_odBoxOk 10
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_46 :
    b3b_09bbaba_odBoxOk 10
      ⟨175, 191, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od10_47 :
    b3b_09bbaba_odBoxOk 10
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbaba_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 10
      48 1 11 1 b3b_09bbaba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od10_47 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
