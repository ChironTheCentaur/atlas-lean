/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A25abaaCore

/-!
# Tile-level gap boxes for `m7a_25abaa` (windows the parent `pcp005` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_25abaa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_25abaa_m11 m7a_25abaa_m12 m7a_25abaa_m22
      m7a_25abaa_m11Col m7a_25abaa_m12Col m7a_25abaa_m22Col
      m7a_25abaa_hsI m7a_25abaa_hσI m7a_25abaa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4114 4117 9880 9890 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_25abaa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_25abaa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_25abaa_m11 m7a_25abaa_m12 m7a_25abaa_m22
    m7a_25abaa_m11Col m7a_25abaa_m12Col m7a_25abaa_m22Col
    (by decide) (by decide) (by decide) m7a_25abaa_mat_ok
    m7a_25abaa_m11Col_ok m7a_25abaa_m12Col_ok m7a_25abaa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_25abaa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_25abaa_pPos m7a_25abaa_pNeg
      m7a_25abaa_pPosCol m7a_25abaa_pNegCol
      4114 4117 9880 9890 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4114 4117 9880 9890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_25abaa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_25abaa_δ0I.Mem s35_scale
      (((9880 + 9890 - (4114 + 4117) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_25abaa_hδI.Mem s35_scale
      (((9890 - 9880 + (4117 - 4114) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_25abaa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_25abaa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_25abaa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_25abaa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_25abaa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_25abaa_psi_ok
    m7a_25abaa_pPosCol_ok m7a_25abaa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_25abaa_od0_g0_0 :
    m7a_25abaa_odBoxOk 0
      ⟨192, 193, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private def m7a_25abaa_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 10, 1, false⟩]
private theorem m7a_25abaa_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_25abaa_pPos m7a_25abaa_pNeg m7a_25abaa_pPosCol m7a_25abaa_pNegCol
      4114 4117 9880 9890 8000 0 48 1 193 64 192 64 m7a_25abaa_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_25abaa_od0_g0 :
    OnRect 4114 4117 9880 9890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_25abaa_alpha 48 1 0
        192 64 193 64) :=
  m7a_25abaa_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    m7a_25abaa_od0_g0_boxes rfl m7a_25abaa_od0_g0_ok

private theorem m7a_25abaa_od1_g0_0 :
    m7a_25abaa_odBoxOk 1
      ⟨64, 65, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private def m7a_25abaa_od1_g0_boxes : List OddFastBox :=
  [⟨64, 65, 32, 46, 13, 1, true⟩]
private theorem m7a_25abaa_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_25abaa_pPos m7a_25abaa_pNeg m7a_25abaa_pPosCol m7a_25abaa_pNegCol
      4114 4117 9880 9890 8000 1 48 1 65 32 64 32 m7a_25abaa_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_25abaa_od1_g0 :
    OnRect 4114 4117 9880 9890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_25abaa_alpha 48 1 1
        64 32 65 32) :=
  m7a_25abaa_gOddSeg 1 64 32 (by decide) 65 32 (by decide)
    m7a_25abaa_od1_g0_boxes rfl m7a_25abaa_od1_g0_ok

private theorem m7a_25abaa_od2_g0_0 :
    m7a_25abaa_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_1 :
    m7a_25abaa_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_2 :
    m7a_25abaa_odBoxOk 2
      ⟨106, 107, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_3 :
    m7a_25abaa_odBoxOk 2
      ⟨107, 108, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_4 :
    m7a_25abaa_odBoxOk 2
      ⟨216, 217, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_5 :
    m7a_25abaa_odBoxOk 2
      ⟨217, 218, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_6 :
    m7a_25abaa_odBoxOk 2
      ⟨218, 219, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_7 :
    m7a_25abaa_odBoxOk 2
      ⟨219, 220, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_8 :
    m7a_25abaa_odBoxOk 2
      ⟨220, 221, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_9 :
    m7a_25abaa_odBoxOk 2
      ⟨221, 222, 64, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_10 :
    m7a_25abaa_odBoxOk 2
      ⟨222, 223, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_11 :
    m7a_25abaa_odBoxOk 2
      ⟨223, 224, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_12 :
    m7a_25abaa_odBoxOk 2
      ⟨448, 449, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_13 :
    m7a_25abaa_odBoxOk 2
      ⟨449, 450, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_14 :
    m7a_25abaa_odBoxOk 2
      ⟨450, 451, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_15 :
    m7a_25abaa_odBoxOk 2
      ⟨451, 453, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_16 :
    m7a_25abaa_odBoxOk 2
      ⟨453, 455, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_17 :
    m7a_25abaa_odBoxOk 2
      ⟨455, 457, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_18 :
    m7a_25abaa_odBoxOk 2
      ⟨457, 459, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_19 :
    m7a_25abaa_odBoxOk 2
      ⟨459, 461, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_20 :
    m7a_25abaa_odBoxOk 2
      ⟨461, 463, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_21 :
    m7a_25abaa_odBoxOk 2
      ⟨463, 465, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_22 :
    m7a_25abaa_odBoxOk 2
      ⟨465, 467, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_23 :
    m7a_25abaa_odBoxOk 2
      ⟨467, 471, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_24 :
    m7a_25abaa_odBoxOk 2
      ⟨471, 475, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_25 :
    m7a_25abaa_odBoxOk 2
      ⟨475, 479, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_26 :
    m7a_25abaa_odBoxOk 2
      ⟨479, 483, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_27 :
    m7a_25abaa_odBoxOk 2
      ⟨483, 487, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_28 :
    m7a_25abaa_odBoxOk 2
      ⟨487, 491, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_29 :
    m7a_25abaa_odBoxOk 2
      ⟨491, 495, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_30 :
    m7a_25abaa_odBoxOk 2
      ⟨495, 499, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_31 :
    m7a_25abaa_odBoxOk 2
      ⟨499, 503, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_32 :
    m7a_25abaa_odBoxOk 2
      ⟨503, 507, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_33 :
    m7a_25abaa_odBoxOk 2
      ⟨507, 511, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_34 :
    m7a_25abaa_odBoxOk 2
      ⟨511, 515, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_35 :
    m7a_25abaa_odBoxOk 2
      ⟨515, 519, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_36 :
    m7a_25abaa_odBoxOk 2
      ⟨519, 523, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_37 :
    m7a_25abaa_odBoxOk 2
      ⟨523, 527, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_38 :
    m7a_25abaa_odBoxOk 2
      ⟨527, 531, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_39 :
    m7a_25abaa_odBoxOk 2
      ⟨531, 535, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_40 :
    m7a_25abaa_odBoxOk 2
      ⟨535, 539, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_41 :
    m7a_25abaa_odBoxOk 2
      ⟨539, 543, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_42 :
    m7a_25abaa_odBoxOk 2
      ⟨543, 547, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_43 :
    m7a_25abaa_odBoxOk 2
      ⟨547, 551, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_44 :
    m7a_25abaa_odBoxOk 2
      ⟨551, 555, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_45 :
    m7a_25abaa_odBoxOk 2
      ⟨555, 559, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_46 :
    m7a_25abaa_odBoxOk 2
      ⟨559, 563, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_47 :
    m7a_25abaa_odBoxOk 2
      ⟨563, 567, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_48 :
    m7a_25abaa_odBoxOk 2
      ⟨567, 571, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_49 :
    m7a_25abaa_odBoxOk 2
      ⟨571, 575, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_50 :
    m7a_25abaa_odBoxOk 2
      ⟨575, 579, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_51 :
    m7a_25abaa_odBoxOk 2
      ⟨579, 583, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_52 :
    m7a_25abaa_odBoxOk 2
      ⟨583, 587, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_53 :
    m7a_25abaa_odBoxOk 2
      ⟨587, 591, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_54 :
    m7a_25abaa_odBoxOk 2
      ⟨591, 595, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od2_g0_55 :
    m7a_25abaa_odBoxOk 2
      ⟨595, 602, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_25abaa_od2_g0_boxes : List OddFastBox :=
  [⟨104, 105, 32, 45, 12, 1, true⟩, ⟨105, 106, 32, 45, 12, 1, true⟩,
   ⟨106, 107, 32, 45, 13, 1, true⟩, ⟨107, 108, 32, 45, 15, 1, true⟩,
   ⟨216, 217, 64, 45, 13, 1, true⟩, ⟨217, 218, 64, 45, 13, 1, true⟩,
   ⟨218, 219, 64, 45, 14, 1, true⟩, ⟨219, 220, 64, 45, 15, 1, true⟩,
   ⟨220, 221, 64, 45, 15, 1, true⟩, ⟨221, 222, 64, 45, 16, 1, true⟩,
   ⟨222, 223, 64, 45, 15, 1, true⟩, ⟨223, 224, 64, 45, 15, 1, true⟩,
   ⟨448, 449, 128, 45, 13, 1, false⟩, ⟨449, 450, 128, 45, 13, 1, false⟩,
   ⟨450, 451, 128, 45, 13, 1, false⟩, ⟨451, 453, 128, 45, 15, 1, false⟩,
   ⟨453, 455, 128, 45, 13, 1, false⟩, ⟨455, 457, 128, 45, 13, 1, false⟩,
   ⟨457, 459, 128, 45, 13, 1, false⟩, ⟨459, 461, 128, 45, 12, 1, false⟩,
   ⟨461, 463, 128, 45, 12, 1, false⟩, ⟨463, 465, 128, 45, 12, 1, false⟩,
   ⟨465, 467, 128, 45, 12, 1, false⟩, ⟨467, 471, 128, 45, 14, 1, false⟩,
   ⟨471, 475, 128, 45, 13, 1, false⟩, ⟨475, 479, 128, 45, 12, 1, false⟩,
   ⟨479, 483, 128, 45, 12, 1, false⟩, ⟨483, 487, 128, 45, 12, 1, false⟩,
   ⟨487, 491, 128, 45, 11, 1, false⟩, ⟨491, 495, 128, 45, 11, 1, false⟩,
   ⟨495, 499, 128, 45, 11, 1, false⟩, ⟨499, 503, 128, 45, 11, 1, false⟩,
   ⟨503, 507, 128, 45, 11, 1, false⟩, ⟨507, 511, 128, 45, 11, 1, false⟩,
   ⟨511, 515, 128, 45, 11, 1, false⟩, ⟨515, 519, 128, 44, 11, 1, false⟩,
   ⟨519, 523, 128, 44, 11, 1, false⟩, ⟨523, 527, 128, 44, 11, 1, false⟩,
   ⟨527, 531, 128, 44, 11, 1, false⟩, ⟨531, 535, 128, 44, 11, 1, false⟩,
   ⟨535, 539, 128, 44, 11, 1, false⟩, ⟨539, 543, 128, 44, 11, 1, false⟩,
   ⟨543, 547, 128, 44, 11, 1, false⟩, ⟨547, 551, 128, 44, 11, 1, false⟩,
   ⟨551, 555, 128, 44, 11, 1, false⟩, ⟨555, 559, 128, 44, 11, 1, false⟩,
   ⟨559, 563, 128, 44, 11, 1, false⟩, ⟨563, 567, 128, 44, 11, 1, false⟩,
   ⟨567, 571, 128, 44, 11, 1, false⟩, ⟨571, 575, 128, 44, 11, 1, false⟩,
   ⟨575, 579, 128, 44, 11, 1, false⟩, ⟨579, 583, 128, 44, 11, 1, false⟩,
   ⟨583, 587, 128, 44, 11, 1, false⟩, ⟨587, 591, 128, 44, 11, 1, false⟩,
   ⟨591, 595, 128, 44, 11, 1, false⟩, ⟨595, 602, 128, 44, 11, 1, false⟩]
private theorem m7a_25abaa_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_25abaa_pPos m7a_25abaa_pNeg m7a_25abaa_pPosCol m7a_25abaa_pNegCol
      4114 4117 9880 9890 8000 2 48 1 602 128 104 32 m7a_25abaa_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od2_g0_55 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_25abaa_od2_g0 :
    OnRect 4114 4117 9880 9890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_25abaa_alpha 48 1 2
        104 32 602 128) :=
  m7a_25abaa_gOddSeg 2 104 32 (by decide) 602 128 (by decide)
    m7a_25abaa_od2_g0_boxes rfl m7a_25abaa_od2_g0_ok

private theorem m7a_25abaa_od3_g0_0 :
    m7a_25abaa_odBoxOk 3
      ⟨1077, 1085, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_1 :
    m7a_25abaa_odBoxOk 3
      ⟨1085, 1093, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_2 :
    m7a_25abaa_odBoxOk 3
      ⟨1093, 1101, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_3 :
    m7a_25abaa_odBoxOk 3
      ⟨1101, 1109, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_4 :
    m7a_25abaa_odBoxOk 3
      ⟨1109, 1117, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_5 :
    m7a_25abaa_odBoxOk 3
      ⟨1117, 1125, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_6 :
    m7a_25abaa_odBoxOk 3
      ⟨1125, 1133, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_7 :
    m7a_25abaa_odBoxOk 3
      ⟨1133, 1141, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_8 :
    m7a_25abaa_odBoxOk 3
      ⟨1141, 1149, 256, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_9 :
    m7a_25abaa_odBoxOk 3
      ⟨1149, 1157, 256, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_10 :
    m7a_25abaa_odBoxOk 3
      ⟨1157, 1161, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_11 :
    m7a_25abaa_odBoxOk 3
      ⟨1161, 1165, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_12 :
    m7a_25abaa_odBoxOk 3
      ⟨1165, 1169, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_13 :
    m7a_25abaa_odBoxOk 3
      ⟨1169, 1173, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_14 :
    m7a_25abaa_odBoxOk 3
      ⟨1173, 1177, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_15 :
    m7a_25abaa_odBoxOk 3
      ⟨1177, 1181, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_16 :
    m7a_25abaa_odBoxOk 3
      ⟨1181, 1185, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_17 :
    m7a_25abaa_odBoxOk 3
      ⟨1185, 1189, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_18 :
    m7a_25abaa_odBoxOk 3
      ⟨1189, 1193, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_19 :
    m7a_25abaa_odBoxOk 3
      ⟨1193, 1197, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_20 :
    m7a_25abaa_odBoxOk 3
      ⟨1197, 1201, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_21 :
    m7a_25abaa_odBoxOk 3
      ⟨1201, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_22 :
    m7a_25abaa_odBoxOk 3
      ⟨1209, 1217, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_23 :
    m7a_25abaa_odBoxOk 3
      ⟨1217, 1225, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_24 :
    m7a_25abaa_odBoxOk 3
      ⟨1225, 1233, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_25 :
    m7a_25abaa_odBoxOk 3
      ⟨1233, 1241, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_26 :
    m7a_25abaa_odBoxOk 3
      ⟨1241, 1249, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_27 :
    m7a_25abaa_odBoxOk 3
      ⟨1249, 1257, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_28 :
    m7a_25abaa_odBoxOk 3
      ⟨1257, 1265, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abaa_od3_g0_29 :
    m7a_25abaa_odBoxOk 3
      ⟨1265, 1273, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m7a_25abaa_od3_g0_boxes : List OddFastBox :=
  [⟨1077, 1085, 256, 44, 12, 1, true⟩, ⟨1085, 1093, 256, 44, 12, 1, true⟩,
   ⟨1093, 1101, 256, 44, 12, 1, true⟩, ⟨1101, 1109, 256, 44, 12, 1, true⟩,
   ⟨1109, 1117, 256, 44, 12, 1, true⟩, ⟨1117, 1125, 256, 44, 13, 1, true⟩,
   ⟨1125, 1133, 256, 44, 14, 1, true⟩, ⟨1133, 1141, 256, 44, 14, 1, true⟩,
   ⟨1141, 1149, 256, 44, 15, 1, true⟩, ⟨1149, 1157, 256, 44, 14, 4, true⟩,
   ⟨1157, 1161, 256, 44, 13, 1, false⟩, ⟨1161, 1165, 256, 44, 13, 1, false⟩,
   ⟨1165, 1169, 256, 44, 13, 1, false⟩, ⟨1169, 1173, 256, 44, 13, 1, false⟩,
   ⟨1173, 1177, 256, 44, 12, 1, false⟩, ⟨1177, 1181, 256, 44, 12, 1, false⟩,
   ⟨1181, 1185, 256, 44, 12, 1, false⟩, ⟨1185, 1189, 256, 44, 12, 1, false⟩,
   ⟨1189, 1193, 256, 44, 12, 1, false⟩, ⟨1193, 1197, 256, 44, 12, 1, false⟩,
   ⟨1197, 1201, 256, 44, 12, 1, false⟩, ⟨1201, 1209, 256, 44, 14, 1, false⟩,
   ⟨1209, 1217, 256, 44, 13, 1, false⟩, ⟨1217, 1225, 256, 44, 12, 1, false⟩,
   ⟨1225, 1233, 256, 44, 12, 1, false⟩, ⟨1233, 1241, 256, 44, 11, 1, false⟩,
   ⟨1241, 1249, 256, 44, 11, 1, false⟩, ⟨1249, 1257, 256, 44, 11, 1, false⟩,
   ⟨1257, 1265, 256, 44, 11, 1, false⟩, ⟨1265, 1273, 256, 44, 10, 1, false⟩]
private theorem m7a_25abaa_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_25abaa_pPos m7a_25abaa_pNeg m7a_25abaa_pPosCol m7a_25abaa_pNegCol
      4114 4117 9880 9890 8000 3 48 1 1273 256 1077 256 m7a_25abaa_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_25abaa_od3_g0_29 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_25abaa_od3_g0 :
    OnRect 4114 4117 9880 9890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_25abaa_alpha 48 1 3
        1077 256 1273 256) :=
  m7a_25abaa_gOddSeg 3 1077 256 (by decide) 1273 256 (by decide)
    m7a_25abaa_od3_g0_boxes rfl m7a_25abaa_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
