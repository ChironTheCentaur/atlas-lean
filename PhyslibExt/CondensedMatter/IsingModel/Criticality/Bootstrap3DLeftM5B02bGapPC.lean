/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B02bCore

/-!
# Tile-level gap boxes for `m5b_02b` (windows the parent `pcp116` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m5b_02b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m5b_02b_m11 m5b_02b_m12 m5b_02b_m22
      m5b_02b_m11Col m5b_02b_m12Col m5b_02b_m22Col
      m5b_02b_hsI m5b_02b_hσI m5b_02b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1018 1021 2505 2510 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_02b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_02b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m5b_02b_m11 m5b_02b_m12 m5b_02b_m22
    m5b_02b_m11Col m5b_02b_m12Col m5b_02b_m22Col
    (by decide) (by decide) (by decide) m5b_02b_mat_ok
    m5b_02b_m11Col_ok m5b_02b_m12Col_ok m5b_02b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m5b_02b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m5b_02b_pPos m5b_02b_pNeg
      m5b_02b_pPosCol m5b_02b_pNegCol
      1018 1021 2505 2510 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1018 1021 2505 2510 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_02b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m5b_02b_δ0I.Mem s35_scale
      (((2505 + 2510 - (1018 + 1021) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m5b_02b_hδI.Mem s35_scale
      (((2510 - 2505 + (1021 - 1018) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_02b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_02b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m5b_02b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m5b_02b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_02b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m5b_02b_psi_ok
    m5b_02b_pPosCol_ok m5b_02b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m5b_02b_ev4_g0_0 :
    m5b_02b_evBoxOk 4
      ⟨671, 673, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_02b_ev4_g0_1 :
    m5b_02b_evBoxOk 4
      ⟨673, 675, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private def m5b_02b_ev4_g0_boxes : List EvenFastBox :=
  [⟨671, 673, 128, 22, 7, 1⟩, ⟨673, 675, 128, 22, 7, 1⟩]
private theorem m5b_02b_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m5b_02b_m11 m5b_02b_m12 m5b_02b_m22
      m5b_02b_m11Col m5b_02b_m12Col m5b_02b_m22Col
      m5b_02b_hsI m5b_02b_hσI m5b_02b_heI
      4 48 1 675 128 671 128 m5b_02b_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m5b_02b_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_02b_ev4_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m5b_02b_ev4_g0 :
    OnRect 1018 1021 2505 2510 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_02b_alpha 48 1 4
        671 128 675 128) :=
  m5b_02b_gEvenSeg 4 671 128 (by decide) 675 128 (by decide)
    m5b_02b_ev4_g0_boxes rfl m5b_02b_ev4_g0_ok

private theorem m5b_02b_od2_g0_0 :
    m5b_02b_odBoxOk 2
      ⟨455, 459, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_1 :
    m5b_02b_odBoxOk 2
      ⟨459, 463, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_2 :
    m5b_02b_odBoxOk 2
      ⟨463, 471, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_3 :
    m5b_02b_odBoxOk 2
      ⟨471, 479, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_4 :
    m5b_02b_odBoxOk 2
      ⟨479, 487, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_5 :
    m5b_02b_odBoxOk 2
      ⟨487, 495, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_6 :
    m5b_02b_odBoxOk 2
      ⟨495, 503, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_7 :
    m5b_02b_odBoxOk 2
      ⟨503, 511, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_8 :
    m5b_02b_odBoxOk 2
      ⟨511, 519, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_9 :
    m5b_02b_odBoxOk 2
      ⟨519, 523, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_10 :
    m5b_02b_odBoxOk 2
      ⟨523, 527, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_11 :
    m5b_02b_odBoxOk 2
      ⟨527, 531, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_12 :
    m5b_02b_odBoxOk 2
      ⟨531, 535, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_13 :
    m5b_02b_odBoxOk 2
      ⟨535, 539, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_14 :
    m5b_02b_odBoxOk 2
      ⟨539, 543, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_15 :
    m5b_02b_odBoxOk 2
      ⟨543, 547, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_16 :
    m5b_02b_odBoxOk 2
      ⟨547, 551, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_17 :
    m5b_02b_odBoxOk 2
      ⟨551, 555, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_18 :
    m5b_02b_odBoxOk 2
      ⟨555, 559, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_19 :
    m5b_02b_odBoxOk 2
      ⟨559, 563, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_20 :
    m5b_02b_odBoxOk 2
      ⟨563, 567, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_21 :
    m5b_02b_odBoxOk 2
      ⟨567, 571, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_22 :
    m5b_02b_odBoxOk 2
      ⟨571, 575, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_23 :
    m5b_02b_odBoxOk 2
      ⟨575, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_24 :
    m5b_02b_odBoxOk 2
      ⟨579, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_25 :
    m5b_02b_odBoxOk 2
      ⟨583, 587, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_26 :
    m5b_02b_odBoxOk 2
      ⟨587, 591, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_27 :
    m5b_02b_odBoxOk 2
      ⟨591, 595, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_28 :
    m5b_02b_odBoxOk 2
      ⟨595, 599, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_29 :
    m5b_02b_odBoxOk 2
      ⟨599, 603, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_30 :
    m5b_02b_odBoxOk 2
      ⟨603, 607, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_31 :
    m5b_02b_odBoxOk 2
      ⟨607, 611, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_32 :
    m5b_02b_odBoxOk 2
      ⟨611, 615, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_33 :
    m5b_02b_odBoxOk 2
      ⟨615, 619, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od2_g0_34 :
    m5b_02b_odBoxOk 2
      ⟨619, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m5b_02b_od2_g0_boxes : List OddFastBox :=
  [⟨455, 459, 128, 45, 10, 1, false⟩, ⟨459, 463, 128, 45, 10, 1, false⟩,
   ⟨463, 471, 128, 45, 13, 1, false⟩, ⟨471, 479, 128, 45, 12, 1, false⟩,
   ⟨479, 487, 128, 45, 12, 1, false⟩, ⟨487, 495, 128, 45, 12, 1, false⟩,
   ⟨495, 503, 128, 45, 12, 1, false⟩, ⟨503, 511, 128, 45, 12, 1, false⟩,
   ⟨511, 519, 128, 45, 13, 1, false⟩, ⟨519, 523, 128, 44, 10, 1, false⟩,
   ⟨523, 527, 128, 44, 10, 1, false⟩, ⟨527, 531, 128, 44, 11, 1, false⟩,
   ⟨531, 535, 128, 44, 11, 1, false⟩, ⟨535, 539, 128, 44, 11, 1, false⟩,
   ⟨539, 543, 128, 44, 11, 1, false⟩, ⟨543, 547, 128, 44, 11, 1, false⟩,
   ⟨547, 551, 128, 44, 11, 1, false⟩, ⟨551, 555, 128, 44, 12, 1, false⟩,
   ⟨555, 559, 128, 44, 12, 1, false⟩, ⟨559, 563, 128, 44, 12, 1, false⟩,
   ⟨563, 567, 128, 44, 12, 1, false⟩, ⟨567, 571, 128, 44, 12, 1, false⟩,
   ⟨571, 575, 128, 44, 13, 1, false⟩, ⟨575, 579, 128, 44, 13, 1, false⟩,
   ⟨579, 583, 128, 44, 13, 1, false⟩, ⟨583, 587, 128, 44, 12, 1, false⟩,
   ⟨587, 591, 128, 44, 12, 1, false⟩, ⟨591, 595, 128, 44, 12, 1, false⟩,
   ⟨595, 599, 128, 44, 11, 1, false⟩, ⟨599, 603, 128, 44, 11, 1, false⟩,
   ⟨603, 607, 128, 44, 11, 1, false⟩, ⟨607, 611, 128, 44, 11, 1, false⟩,
   ⟨611, 615, 128, 44, 10, 1, false⟩, ⟨615, 619, 128, 44, 10, 1, false⟩,
   ⟨619, 627, 128, 44, 12, 1, false⟩]
private theorem m5b_02b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_02b_pPos m5b_02b_pNeg m5b_02b_pPosCol m5b_02b_pNegCol
      1018 1021 2505 2510 2000 2 48 1 627 128 455 128 m5b_02b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od2_g0_34 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_02b_od2_g0 :
    OnRect 1018 1021 2505 2510 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_02b_alpha 48 1 2
        455 128 627 128) :=
  m5b_02b_gOddSeg 2 455 128 (by decide) 627 128 (by decide)
    m5b_02b_od2_g0_boxes rfl m5b_02b_od2_g0_ok

private theorem m5b_02b_od3_g0_0 :
    m5b_02b_odBoxOk 3
      ⟨4183, 4215, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_1 :
    m5b_02b_odBoxOk 3
      ⟨4215, 4247, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_2 :
    m5b_02b_odBoxOk 3
      ⟨4247, 4279, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_3 :
    m5b_02b_odBoxOk 3
      ⟨4279, 4311, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_4 :
    m5b_02b_odBoxOk 3
      ⟨4311, 4343, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_5 :
    m5b_02b_odBoxOk 3
      ⟨4343, 4375, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_6 :
    m5b_02b_odBoxOk 3
      ⟨4375, 4407, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_7 :
    m5b_02b_odBoxOk 3
      ⟨4407, 4439, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_8 :
    m5b_02b_odBoxOk 3
      ⟨4439, 4471, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_9 :
    m5b_02b_odBoxOk 3
      ⟨4471, 4503, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_10 :
    m5b_02b_odBoxOk 3
      ⟨4503, 4535, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_11 :
    m5b_02b_odBoxOk 3
      ⟨4535, 4567, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_12 :
    m5b_02b_odBoxOk 3
      ⟨4567, 4599, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_13 :
    m5b_02b_odBoxOk 3
      ⟨4599, 4631, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_14 :
    m5b_02b_odBoxOk 3
      ⟨4631, 4647, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_15 :
    m5b_02b_odBoxOk 3
      ⟨4647, 4663, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_16 :
    m5b_02b_odBoxOk 3
      ⟨4663, 4695, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_17 :
    m5b_02b_odBoxOk 3
      ⟨4695, 4727, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_18 :
    m5b_02b_odBoxOk 3
      ⟨4727, 4759, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_19 :
    m5b_02b_odBoxOk 3
      ⟨4759, 4791, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_20 :
    m5b_02b_odBoxOk 3
      ⟨4791, 4823, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_21 :
    m5b_02b_odBoxOk 3
      ⟨4823, 4855, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od3_g0_22 :
    m5b_02b_odBoxOk 3
      ⟨4855, 4887, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_02b_od3_g0_boxes : List OddFastBox :=
  [⟨4183, 4215, 1024, 44, 11, 1, true⟩, ⟨4215, 4247, 1024, 44, 11, 1, true⟩,
   ⟨4247, 4279, 1024, 44, 11, 1, true⟩, ⟨4279, 4311, 1024, 44, 12, 1, true⟩,
   ⟨4311, 4343, 1024, 44, 12, 1, true⟩, ⟨4343, 4375, 1024, 44, 12, 1, true⟩,
   ⟨4375, 4407, 1024, 44, 13, 1, true⟩, ⟨4407, 4439, 1024, 44, 13, 1, true⟩,
   ⟨4439, 4471, 1024, 44, 14, 1, true⟩, ⟨4471, 4503, 1024, 44, 15, 1, true⟩,
   ⟨4503, 4535, 1024, 44, 15, 1, true⟩, ⟨4535, 4567, 1024, 44, 15, 1, true⟩,
   ⟨4567, 4599, 1024, 44, 14, 1, true⟩, ⟨4599, 4631, 1024, 44, 13, 1, true⟩,
   ⟨4631, 4647, 1024, 44, 11, 1, false⟩, ⟨4647, 4663, 1024, 44, 11, 1, false⟩,
   ⟨4663, 4695, 1024, 44, 13, 1, false⟩, ⟨4695, 4727, 1024, 44, 12, 1, false⟩,
   ⟨4727, 4759, 1024, 44, 11, 1, false⟩, ⟨4759, 4791, 1024, 44, 11, 1, false⟩,
   ⟨4791, 4823, 1024, 44, 11, 1, false⟩, ⟨4823, 4855, 1024, 44, 11, 1, false⟩,
   ⟨4855, 4887, 1024, 44, 10, 1, false⟩]
private theorem m5b_02b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_02b_pPos m5b_02b_pNeg m5b_02b_pPosCol m5b_02b_pNegCol
      1018 1021 2505 2510 2000 3 48 1 4887 1024 4183 1024 m5b_02b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od3_g0_22 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_02b_od3_g0 :
    OnRect 1018 1021 2505 2510 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_02b_alpha 48 1 3
        4183 1024 4887 1024) :=
  m5b_02b_gOddSeg 3 4183 1024 (by decide) 4887 1024 (by decide)
    m5b_02b_od3_g0_boxes rfl m5b_02b_od3_g0_ok

private theorem m5b_02b_od4_g0_0 :
    m5b_02b_odBoxOk 4
      ⟨3042, 3055, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od4_g0_1 :
    m5b_02b_odBoxOk 4
      ⟨3055, 3068, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od4_g0_2 :
    m5b_02b_odBoxOk 4
      ⟨3068, 3081, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od4_g0_3 :
    m5b_02b_odBoxOk 4
      ⟨3081, 3094, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od4_g0_4 :
    m5b_02b_odBoxOk 4
      ⟨3094, 3107, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od4_g0_5 :
    m5b_02b_odBoxOk 4
      ⟨3107, 3120, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od4_g0_6 :
    m5b_02b_odBoxOk 4
      ⟨3120, 3133, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od4_g0_7 :
    m5b_02b_odBoxOk 4
      ⟨3133, 3146, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_02b_od4_g0_boxes : List OddFastBox :=
  [⟨3042, 3055, 512, 43, 10, 1, false⟩, ⟨3055, 3068, 512, 43, 11, 1, false⟩,
   ⟨3068, 3081, 512, 43, 11, 1, false⟩, ⟨3081, 3094, 512, 42, 11, 1, false⟩,
   ⟨3094, 3107, 512, 42, 11, 1, false⟩, ⟨3107, 3120, 512, 42, 11, 1, false⟩,
   ⟨3120, 3133, 512, 42, 10, 1, false⟩, ⟨3133, 3146, 512, 42, 10, 1, false⟩]
private theorem m5b_02b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_02b_pPos m5b_02b_pNeg m5b_02b_pPosCol m5b_02b_pNegCol
      1018 1021 2505 2510 2000 4 48 1 3146 512 3042 512 m5b_02b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_02b_od4_g0 :
    OnRect 1018 1021 2505 2510 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_02b_alpha 48 1 4
        3042 512 3146 512) :=
  m5b_02b_gOddSeg 4 3042 512 (by decide) 3146 512 (by decide)
    m5b_02b_od4_g0_boxes rfl m5b_02b_od4_g0_ok

private theorem m5b_02b_od5_g0_0 :
    m5b_02b_odBoxOk 5
      ⟨3367, 3378, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od5_g0_1 :
    m5b_02b_odBoxOk 5
      ⟨3378, 3389, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od5_g0_2 :
    m5b_02b_odBoxOk 5
      ⟨3389, 3400, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od5_g0_3 :
    m5b_02b_odBoxOk 5
      ⟨3400, 3411, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od5_g0_4 :
    m5b_02b_odBoxOk 5
      ⟨3411, 3422, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od5_g0_5 :
    m5b_02b_odBoxOk 5
      ⟨3422, 3433, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od5_g0_6 :
    m5b_02b_odBoxOk 5
      ⟨3433, 3444, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_02b_od5_g0_7 :
    m5b_02b_odBoxOk 5
      ⟨3444, 3455, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_02b_od5_g0_boxes : List OddFastBox :=
  [⟨3367, 3378, 512, 42, 11, 1, false⟩, ⟨3378, 3389, 512, 42, 11, 1, false⟩,
   ⟨3389, 3400, 512, 42, 11, 1, false⟩, ⟨3400, 3411, 512, 42, 10, 1, false⟩,
   ⟨3411, 3422, 512, 42, 10, 1, false⟩, ⟨3422, 3433, 512, 42, 10, 1, false⟩,
   ⟨3433, 3444, 512, 42, 10, 1, false⟩, ⟨3444, 3455, 512, 42, 10, 1, false⟩]
private theorem m5b_02b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_02b_pPos m5b_02b_pNeg m5b_02b_pPosCol m5b_02b_pNegCol
      1018 1021 2505 2510 2000 5 48 1 3455 512 3367 512 m5b_02b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_02b_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_02b_od5_g0 :
    OnRect 1018 1021 2505 2510 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_02b_alpha 48 1 5
        3367 512 3455 512) :=
  m5b_02b_gOddSeg 5 3367 512 (by decide) 3455 512 (by decide)
    m5b_02b_od5_g0_boxes rfl m5b_02b_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
