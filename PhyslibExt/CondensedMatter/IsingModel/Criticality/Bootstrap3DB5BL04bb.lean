/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbOdd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbOdd13

/-!
# Mixed Odd (Final) for `[0.51805,0.5184]x[1.383969,1.384437]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [43..46]` for `b5bl_04bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_04bb_od43_0 :
    b5bl_04bb_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od43_1 :
    b5bl_04bb_odBoxOk 43
      ⟨178, 179, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od43_2 :
    b5bl_04bb_odBoxOk 43
      ⟨179, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od43_3 :
    b5bl_04bb_odBoxOk 43
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od43_4 :
    b5bl_04bb_odBoxOk 43
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od43_5 :
    b5bl_04bb_odBoxOk 43
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 43
      48 1 44 1 b5bl_04bb_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od43_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_04bb_od44_0 :
    b5bl_04bb_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od44_1 :
    b5bl_04bb_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od44_2 :
    b5bl_04bb_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od44_3 :
    b5bl_04bb_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 44
      48 1 45 1 b5bl_04bb_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_04bb_od45_0 :
    b5bl_04bb_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od45_1 :
    b5bl_04bb_odBoxOk 45
      ⟨186, 187, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od45_2 :
    b5bl_04bb_odBoxOk 45
      ⟨187, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od45_3 :
    b5bl_04bb_odBoxOk 45
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 45
      48 1 46 1 b5bl_04bb_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od45_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od45_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_04bb_od46_0 :
    b5bl_04bb_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od46_1 :
    b5bl_04bb_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 46
      48 1 47 1 b5bl_04bb_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_04bb_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000
      48 1 b5bl_04bb_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b5bl_04bb_od0_ok
  | 1 => exact b5bl_04bb_od1_ok
  | 2 => exact b5bl_04bb_od2_ok
  | 3 => exact b5bl_04bb_od3_ok
  | 4 => exact b5bl_04bb_od4_ok
  | 5 => exact b5bl_04bb_od5_ok
  | 6 => exact b5bl_04bb_od6_ok
  | 7 => exact b5bl_04bb_od7_ok
  | 8 => exact b5bl_04bb_od8_ok
  | 9 => exact b5bl_04bb_od9_ok
  | 10 => exact b5bl_04bb_od10_ok
  | 11 => exact b5bl_04bb_od11_ok
  | 12 => exact b5bl_04bb_od12_ok
  | 13 => exact b5bl_04bb_od13_ok
  | 14 => exact b5bl_04bb_od14_ok
  | 15 => exact b5bl_04bb_od15_ok
  | 16 => exact b5bl_04bb_od16_ok
  | 17 => exact b5bl_04bb_od17_ok
  | 18 => exact b5bl_04bb_od18_ok
  | 19 => exact b5bl_04bb_od19_ok
  | 20 => exact b5bl_04bb_od20_ok
  | 21 => exact b5bl_04bb_od21_ok
  | 22 => exact b5bl_04bb_od22_ok
  | 23 => exact b5bl_04bb_od23_ok
  | 24 => exact b5bl_04bb_od24_ok
  | 25 => exact b5bl_04bb_od25_ok
  | 26 => exact b5bl_04bb_od26_ok
  | 27 => exact b5bl_04bb_od27_ok
  | 28 => exact b5bl_04bb_od28_ok
  | 29 => exact b5bl_04bb_od29_ok
  | 30 => exact b5bl_04bb_od30_ok
  | 31 => exact b5bl_04bb_od31_ok
  | 32 => exact b5bl_04bb_od32_ok
  | 33 => exact b5bl_04bb_od33_ok
  | 34 => exact b5bl_04bb_od34_ok
  | 35 => exact b5bl_04bb_od35_ok
  | 36 => exact b5bl_04bb_od36_ok
  | 37 => exact b5bl_04bb_od37_ok
  | 38 => exact b5bl_04bb_od38_ok
  | 39 => exact b5bl_04bb_od39_ok
  | 40 => exact b5bl_04bb_od40_ok
  | 41 => exact b5bl_04bb_od41_ok
  | 42 => exact b5bl_04bb_od42_ok
  | 43 => exact b5bl_04bb_od43_ok
  | 44 => exact b5bl_04bb_od44_ok
  | 45 => exact b5bl_04bb_od45_ok
  | 46 => exact b5bl_04bb_od46_ok
  | _ + 47 => simp [b5bl_04bb_oddSpins] at hℓ

theorem b5bl_04bb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (82888 : ℝ) / 160000 ≤ ds) (hs1 : ds ≤ (82944 : ℝ) / 160000)
    (he0 : (221435 : ℝ) / 160000 ≤ de) (he1 : de ≤ (221510 : ℝ) / 160000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b5bl_04bb_excluded_of_parts
    b5bl_04bb_coneE_ok b5bl_04bb_coneP_ok b5bl_04bb_coneN_ok
    b5bl_04bb_even_ok
    b5bl_04bb_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
