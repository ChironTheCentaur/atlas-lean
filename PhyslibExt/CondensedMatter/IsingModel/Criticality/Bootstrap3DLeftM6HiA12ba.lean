/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12baCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12baEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12baOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12baOdd1

/-!
# Mixed Odd Continuum (Final) for `[0.5145, 0.5170] x [1.0250, 1.0375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [33..38]` for `lm6HiA12ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiA12ba_od33_0 :
    lm6HiA12ba_odBoxOk 33 ⟨68, 69, 2, 6, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od33_1 :
    lm6HiA12ba_odBoxOk 33 ⟨69, 70, 2, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od33_2 :
    lm6HiA12ba_odBoxOk 33 ⟨35, 36, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od33_3 :
    lm6HiA12ba_odBoxOk 33 ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od33_4 :
    lm6HiA12ba_odBoxOk 33 ⟨37, 39, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od33_5 :
    lm6HiA12ba_odBoxOk 33 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12ba_pPos lm6HiA12ba_pNeg
      lm6HiA12ba_pPosCol lm6HiA12ba_pNegCol 1029 1034 2050 2075 2000 33
      40 1 34 1 lm6HiA12ba_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od33_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12ba_od34_0 :
    lm6HiA12ba_odBoxOk 34 ⟨70, 71, 2, 5, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od34_1 :
    lm6HiA12ba_odBoxOk 34 ⟨71, 72, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od34_2 :
    lm6HiA12ba_odBoxOk 34 ⟨36, 37, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od34_3 :
    lm6HiA12ba_odBoxOk 34 ⟨37, 39, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od34_4 :
    lm6HiA12ba_odBoxOk 34 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12ba_pPos lm6HiA12ba_pNeg
      lm6HiA12ba_pPosCol lm6HiA12ba_pNegCol 1029 1034 2050 2075 2000 34
      40 1 35 1 lm6HiA12ba_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od34_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12ba_od35_0 :
    lm6HiA12ba_odBoxOk 35 ⟨72, 73, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od35_1 :
    lm6HiA12ba_odBoxOk 35 ⟨73, 74, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od35_2 :
    lm6HiA12ba_odBoxOk 35 ⟨37, 38, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od35_3 :
    lm6HiA12ba_odBoxOk 35 ⟨38, 40, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od35_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12ba_pPos lm6HiA12ba_pNeg
      lm6HiA12ba_pPosCol lm6HiA12ba_pNegCol 1029 1034 2050 2075 2000 35
      40 1 36 1 lm6HiA12ba_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od35_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12ba_od36_0 :
    lm6HiA12ba_odBoxOk 36 ⟨74, 75, 2, 3, 3, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od36_1 :
    lm6HiA12ba_odBoxOk 36 ⟨75, 76, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od36_2 :
    lm6HiA12ba_odBoxOk 36 ⟨38, 39, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od36_3 :
    lm6HiA12ba_odBoxOk 36 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od36_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12ba_pPos lm6HiA12ba_pNeg
      lm6HiA12ba_pPosCol lm6HiA12ba_pNegCol 1029 1034 2050 2075 2000 36
      40 1 37 1 lm6HiA12ba_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od36_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12ba_od37_0 :
    lm6HiA12ba_odBoxOk 37 ⟨76, 77, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od37_1 :
    lm6HiA12ba_odBoxOk 37 ⟨77, 78, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od37_2 :
    lm6HiA12ba_odBoxOk 37 ⟨39, 40, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od37_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12ba_pPos lm6HiA12ba_pNeg
      lm6HiA12ba_pPosCol lm6HiA12ba_pNegCol 1029 1034 2050 2075 2000 37
      40 1 38 1 lm6HiA12ba_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od37_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12ba_od38_0 :
    lm6HiA12ba_odBoxOk 38 ⟨78, 79, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od38_1 :
    lm6HiA12ba_odBoxOk 38 ⟨79, 80, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12ba_od38_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12ba_pPos lm6HiA12ba_pNeg
      lm6HiA12ba_pPosCol lm6HiA12ba_pNegCol 1029 1034 2050 2075 2000 38
      40 1 39 1 lm6HiA12ba_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12ba_od38_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12ba_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm6HiA12ba_pPos lm6HiA12ba_pNeg
      lm6HiA12ba_pPosCol lm6HiA12ba_pNegCol 1029 1034 2050 2075 2000
      40 1 lm6HiA12ba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm6HiA12ba_od0_ok
  | 1 => exact lm6HiA12ba_od1_ok
  | 2 => exact lm6HiA12ba_od2_ok
  | 3 => exact lm6HiA12ba_od3_ok
  | 4 => exact lm6HiA12ba_od4_ok
  | 5 => exact lm6HiA12ba_od5_ok
  | 6 => exact lm6HiA12ba_od6_ok
  | 7 => exact lm6HiA12ba_od7_ok
  | 8 => exact lm6HiA12ba_od8_ok
  | 9 => exact lm6HiA12ba_od9_ok
  | 10 => exact lm6HiA12ba_od10_ok
  | 11 => exact lm6HiA12ba_od11_ok
  | 12 => exact lm6HiA12ba_od12_ok
  | 13 => exact lm6HiA12ba_od13_ok
  | 14 => exact lm6HiA12ba_od14_ok
  | 15 => exact lm6HiA12ba_od15_ok
  | 16 => exact lm6HiA12ba_od16_ok
  | 17 => exact lm6HiA12ba_od17_ok
  | 18 => exact lm6HiA12ba_od18_ok
  | 19 => exact lm6HiA12ba_od19_ok
  | 20 => exact lm6HiA12ba_od20_ok
  | 21 => exact lm6HiA12ba_od21_ok
  | 22 => exact lm6HiA12ba_od22_ok
  | 23 => exact lm6HiA12ba_od23_ok
  | 24 => exact lm6HiA12ba_od24_ok
  | 25 => exact lm6HiA12ba_od25_ok
  | 26 => exact lm6HiA12ba_od26_ok
  | 27 => exact lm6HiA12ba_od27_ok
  | 28 => exact lm6HiA12ba_od28_ok
  | 29 => exact lm6HiA12ba_od29_ok
  | 30 => exact lm6HiA12ba_od30_ok
  | 31 => exact lm6HiA12ba_od31_ok
  | 32 => exact lm6HiA12ba_od32_ok
  | 33 => exact lm6HiA12ba_od33_ok
  | 34 => exact lm6HiA12ba_od34_ok
  | 35 => exact lm6HiA12ba_od35_ok
  | 36 => exact lm6HiA12ba_od36_ok
  | 37 => exact lm6HiA12ba_od37_ok
  | 38 => exact lm6HiA12ba_od38_ok
  | _ + 39 => simp [lm6HiA12ba_oddSpins] at hℓ

theorem lm6HiA12ba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1029 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1034 : ℝ) / 2000)
    (he0 : (2050 : ℝ) / 2000 ≤ de) (he1 : de ≤ (2075 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm6HiA12ba_excluded_of_parts
    lm6HiA12ba_coneE_ok lm6HiA12ba_coneP_ok lm6HiA12ba_coneN_ok
    lm6HiA12ba_even_ok
    lm6HiA12ba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
