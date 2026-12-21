/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B04aaCore

/-!
# Tile-level gap boxes for `b3b_04aa` (windows the parent `pcp091` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b3b_04aa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b3b_04aa_m11 b3b_04aa_m12 b3b_04aa_m22
      b3b_04aa_m11Col b3b_04aa_m12Col b3b_04aa_m22Col
      b3b_04aa_hsI b3b_04aa_hσI b3b_04aa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5184 12840 12855 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3b_04aa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3b_04aa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b3b_04aa_m11 b3b_04aa_m12 b3b_04aa_m22
    b3b_04aa_m11Col b3b_04aa_m12Col b3b_04aa_m22Col
    (by decide) (by decide) (by decide) b3b_04aa_mat_ok
    b3b_04aa_m11Col_ok b3b_04aa_m12Col_ok b3b_04aa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b3b_04aa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b3b_04aa_pPos b3b_04aa_pNeg
      b3b_04aa_pPosCol b3b_04aa_pNegCol
      5170 5184 12840 12855 10000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5184 12840 12855 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_04aa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b3b_04aa_δ0I.Mem s35_scale
      (((12840 + 12855 - (5170 + 5184) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b3b_04aa_hδI.Mem s35_scale
      (((12855 - 12840 + (5184 - 5170) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3b_04aa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3b_04aa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b3b_04aa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b3b_04aa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3b_04aa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b3b_04aa_psi_ok
    b3b_04aa_pPosCol_ok b3b_04aa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b3b_04aa_od2_g0_0 :
    b3b_04aa_odBoxOk 2
      ⟨1732, 1747, 512, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od2_g0_1 :
    b3b_04aa_odBoxOk 2
      ⟨3494, 3509, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od2_g0_2 :
    b3b_04aa_odBoxOk 2
      ⟨3509, 3524, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od2_g0_3 :
    b3b_04aa_odBoxOk 2
      ⟨3524, 3539, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od2_g0_4 :
    b3b_04aa_odBoxOk 2
      ⟨3539, 3554, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od2_g0_5 :
    b3b_04aa_odBoxOk 2
      ⟨3554, 3569, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od2_g0_6 :
    b3b_04aa_odBoxOk 2
      ⟨3569, 3584, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od2_g0_7 :
    b3b_04aa_odBoxOk 2
      ⟨7168, 7183, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od2_g0_8 :
    b3b_04aa_odBoxOk 2
      ⟨7183, 7198, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od2_g0_9 :
    b3b_04aa_odBoxOk 2
      ⟨7198, 7213, 2048, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od2_g0_10 :
    b3b_04aa_odBoxOk 2
      ⟨7213, 7228, 2048, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od2_g0_11 :
    b3b_04aa_odBoxOk 2
      ⟨3614, 3629, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od2_g0_12 :
    b3b_04aa_odBoxOk 2
      ⟨3629, 3644, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od2_g0_13 :
    b3b_04aa_odBoxOk 2
      ⟨3644, 3659, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od2_g0_14 :
    b3b_04aa_odBoxOk 2
      ⟨3659, 3674, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od2_g0_15 :
    b3b_04aa_odBoxOk 2
      ⟨3674, 3689, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od2_g0_16 :
    b3b_04aa_odBoxOk 2
      ⟨3689, 3704, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private def b3b_04aa_od2_g0_boxes : List OddFastBox :=
  [⟨1732, 1747, 512, 45, 16, 1, true⟩, ⟨3494, 3509, 1024, 45, 13, 1, true⟩,
   ⟨3509, 3524, 1024, 45, 14, 1, true⟩, ⟨3524, 3539, 1024, 45, 15, 1, true⟩,
   ⟨3539, 3554, 1024, 45, 15, 1, true⟩, ⟨3554, 3569, 1024, 45, 15, 1, true⟩,
   ⟨3569, 3584, 1024, 45, 15, 1, true⟩, ⟨7168, 7183, 2048, 51, 14, 1, false⟩,
   ⟨7183, 7198, 2048, 51, 14, 1, false⟩, ⟨7198, 7213, 2048, 51, 13, 1, false⟩,
   ⟨7213, 7228, 2048, 51, 13, 1, false⟩, ⟨3614, 3629, 1024, 45, 15, 1, false⟩,
   ⟨3629, 3644, 1024, 45, 14, 1, false⟩, ⟨3644, 3659, 1024, 45, 13, 1, false⟩,
   ⟨3659, 3674, 1024, 45, 13, 1, false⟩, ⟨3674, 3689, 1024, 45, 12, 1, false⟩,
   ⟨3689, 3704, 1024, 45, 12, 1, false⟩]
private theorem b3b_04aa_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_04aa_pPos b3b_04aa_pNeg b3b_04aa_pPosCol b3b_04aa_pNegCol
      5170 5184 12840 12855 10000 2 48 1 3704 1024 1732 512 b3b_04aa_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od2_g0_16 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_04aa_od2_g0 :
    OnRect 5170 5184 12840 12855 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_04aa_alpha 48 1 2
        1732 512 3704 1024) :=
  b3b_04aa_gOddSeg 2 1732 512 (by decide) 3704 1024 (by decide)
    b3b_04aa_od2_g0_boxes rfl b3b_04aa_od2_g0_ok

private theorem b3b_04aa_od3_g0_0 :
    b3b_04aa_odBoxOk 3
      ⟨2269, 2280, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_1 :
    b3b_04aa_odBoxOk 3
      ⟨2280, 2291, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_2 :
    b3b_04aa_odBoxOk 3
      ⟨2291, 2302, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_3 :
    b3b_04aa_odBoxOk 3
      ⟨2302, 2313, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_4 :
    b3b_04aa_odBoxOk 3
      ⟨4626, 4637, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_5 :
    b3b_04aa_odBoxOk 3
      ⟨4637, 4648, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_6 :
    b3b_04aa_odBoxOk 3
      ⟨4648, 4659, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_7 :
    b3b_04aa_odBoxOk 3
      ⟨4659, 4670, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_8 :
    b3b_04aa_odBoxOk 3
      ⟨4670, 4681, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_9 :
    b3b_04aa_odBoxOk 3
      ⟨4681, 4692, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_10 :
    b3b_04aa_odBoxOk 3
      ⟨4692, 4703, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_11 :
    b3b_04aa_odBoxOk 3
      ⟨4703, 4714, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_12 :
    b3b_04aa_odBoxOk 3
      ⟨4714, 4725, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_13 :
    b3b_04aa_odBoxOk 3
      ⟨4725, 4736, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_14 :
    b3b_04aa_odBoxOk 3
      ⟨4736, 4747, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_15 :
    b3b_04aa_odBoxOk 3
      ⟨4747, 4758, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_16 :
    b3b_04aa_odBoxOk 3
      ⟨4758, 4769, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_17 :
    b3b_04aa_odBoxOk 3
      ⟨4769, 4780, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_18 :
    b3b_04aa_odBoxOk 3
      ⟨4780, 4791, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_19 :
    b3b_04aa_odBoxOk 3
      ⟨4791, 4813, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_20 :
    b3b_04aa_odBoxOk 3
      ⟨4813, 4835, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_21 :
    b3b_04aa_odBoxOk 3
      ⟨4835, 4857, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_22 :
    b3b_04aa_odBoxOk 3
      ⟨9714, 9747, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04aa_od3_g0_23 :
    b3b_04aa_odBoxOk 3
      ⟨9747, 9780, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def b3b_04aa_od3_g0_boxes : List OddFastBox :=
  [⟨2269, 2280, 512, 44, 13, 1, true⟩, ⟨2280, 2291, 512, 44, 13, 1, true⟩,
   ⟨2291, 2302, 512, 44, 13, 1, true⟩, ⟨2302, 2313, 512, 44, 14, 1, true⟩,
   ⟨4626, 4637, 1024, 44, 13, 1, false⟩, ⟨4637, 4648, 1024, 44, 13, 1, false⟩,
   ⟨4648, 4659, 1024, 44, 13, 1, false⟩, ⟨4659, 4670, 1024, 44, 13, 1, false⟩,
   ⟨4670, 4681, 1024, 44, 13, 1, false⟩, ⟨4681, 4692, 1024, 44, 13, 1, false⟩,
   ⟨4692, 4703, 1024, 44, 13, 1, false⟩, ⟨4703, 4714, 1024, 44, 13, 1, false⟩,
   ⟨4714, 4725, 1024, 44, 13, 1, false⟩, ⟨4725, 4736, 1024, 44, 13, 1, false⟩,
   ⟨4736, 4747, 1024, 44, 13, 1, false⟩, ⟨4747, 4758, 1024, 44, 13, 1, false⟩,
   ⟨4758, 4769, 1024, 44, 13, 1, false⟩, ⟨4769, 4780, 1024, 44, 12, 1, false⟩,
   ⟨4780, 4791, 1024, 44, 12, 1, false⟩, ⟨4791, 4813, 1024, 44, 15, 1, false⟩,
   ⟨4813, 4835, 1024, 44, 14, 1, false⟩, ⟨4835, 4857, 1024, 44, 13, 1, false⟩,
   ⟨9714, 9747, 2048, 44, 12, 1, false⟩, ⟨9747, 9780, 2048, 44, 12, 1, false⟩]
private theorem b3b_04aa_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_04aa_pPos b3b_04aa_pNeg b3b_04aa_pPosCol b3b_04aa_pNegCol
      5170 5184 12840 12855 10000 3 48 1 9780 2048 2269 512 b3b_04aa_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_04aa_od3_g0_23 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_04aa_od3_g0 :
    OnRect 5170 5184 12840 12855 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_04aa_alpha 48 1 3
        2269 512 9780 2048) :=
  b3b_04aa_gOddSeg 3 2269 512 (by decide) 9780 2048 (by decide)
    b3b_04aa_od3_g0_boxes rfl b3b_04aa_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
