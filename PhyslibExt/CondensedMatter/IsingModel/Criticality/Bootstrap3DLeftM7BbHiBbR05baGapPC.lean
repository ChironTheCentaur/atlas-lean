/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR05baCore

/-!
# Tile-level gap boxes for `m7hbbr_05ba` (windows the parent `pcp027` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7hbbr_05ba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7hbbr_05ba_m11 m7hbbr_05ba_m12 m7hbbr_05ba_m22
      m7hbbr_05ba_m11Col m7hbbr_05ba_m12Col m7hbbr_05ba_m22Col
      m7hbbr_05ba_hsI m7hbbr_05ba_hσI m7hbbr_05ba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 32936 32960 88050 88095 64000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7hbbr_05ba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7hbbr_05ba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7hbbr_05ba_m11 m7hbbr_05ba_m12 m7hbbr_05ba_m22
    m7hbbr_05ba_m11Col m7hbbr_05ba_m12Col m7hbbr_05ba_m22Col
    (by decide) (by decide) (by decide) m7hbbr_05ba_mat_ok
    m7hbbr_05ba_m11Col_ok m7hbbr_05ba_m12Col_ok m7hbbr_05ba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7hbbr_05ba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7hbbr_05ba_pPos m7hbbr_05ba_pNeg
      m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 32936 32960 88050 88095 64000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hbbr_05ba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7hbbr_05ba_δ0I.Mem s35_scale
      (((88050 + 88095 - (32936 + 32960) : ℤ) : ℝ) / ((2 * 64000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7hbbr_05ba_hδI.Mem s35_scale
      (((88095 - 88050 + (32960 - 32936) : ℤ) : ℝ) / ((2 * 64000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7hbbr_05ba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7hbbr_05ba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7hbbr_05ba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7hbbr_05ba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7hbbr_05ba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7hbbr_05ba_psi_ok
    m7hbbr_05ba_pPosCol_ok m7hbbr_05ba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7hbbr_05ba_ev2_g0_0 :
    m7hbbr_05ba_evBoxOk 2
      ⟨708, 709, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_ev2_g0_1 :
    m7hbbr_05ba_evBoxOk 2
      ⟨709, 710, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_ev2_g0_2 :
    m7hbbr_05ba_evBoxOk 2
      ⟨710, 711, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_ev2_g0_3 :
    m7hbbr_05ba_evBoxOk 2
      ⟨711, 712, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_ev2_g0_4 :
    m7hbbr_05ba_evBoxOk 2
      ⟨712, 713, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_ev2_g0_5 :
    m7hbbr_05ba_evBoxOk 2
      ⟨713, 714, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_ev2_g0_6 :
    m7hbbr_05ba_evBoxOk 2
      ⟨714, 715, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_ev2_g0_7 :
    m7hbbr_05ba_evBoxOk 2
      ⟨715, 716, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private def m7hbbr_05ba_ev2_g0_boxes : List EvenFastBox :=
  [⟨708, 709, 128, 22, 7, 1⟩, ⟨709, 710, 128, 22, 7, 1⟩, ⟨710, 711, 128, 22, 7, 1⟩,
   ⟨711, 712, 128, 22, 7, 1⟩, ⟨712, 713, 128, 22, 7, 1⟩, ⟨713, 714, 128, 22, 7, 1⟩,
   ⟨714, 715, 128, 22, 7, 1⟩, ⟨715, 716, 128, 22, 7, 1⟩]
private theorem m7hbbr_05ba_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_m11 m7hbbr_05ba_m12 m7hbbr_05ba_m22
      m7hbbr_05ba_m11Col m7hbbr_05ba_m12Col m7hbbr_05ba_m22Col
      m7hbbr_05ba_hsI m7hbbr_05ba_hσI m7hbbr_05ba_heI
      2 48 1 716 128 708 128 m7hbbr_05ba_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7hbbr_05ba_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hbbr_05ba_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hbbr_05ba_ev2_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hbbr_05ba_ev2_g0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hbbr_05ba_ev2_g0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hbbr_05ba_ev2_g0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hbbr_05ba_ev2_g0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hbbr_05ba_ev2_g0_7 <|
  checkEvenSegFast_nil (by decide)

private theorem m7hbbr_05ba_ev2_g0 :
    OnRect 32936 32960 88050 88095 64000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7hbbr_05ba_alpha 48 1 2
        708 128 716 128) :=
  m7hbbr_05ba_gEvenSeg 2 708 128 (by decide) 716 128 (by decide)
    m7hbbr_05ba_ev2_g0_boxes rfl m7hbbr_05ba_ev2_g0_ok

private theorem m7hbbr_05ba_ev6_g0_0 :
    m7hbbr_05ba_evBoxOk 6
      ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_ev6_g0_1 :
    m7hbbr_05ba_evBoxOk 6
      ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_ev6_g0_2 :
    m7hbbr_05ba_evBoxOk 6
      ⟨1795, 1796, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private def m7hbbr_05ba_ev6_g0_boxes : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 7, 1⟩, ⟨1793, 1795, 256, 21, 6, 1⟩, ⟨1795, 1796, 256, 25, 5, 1⟩]
private theorem m7hbbr_05ba_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_m11 m7hbbr_05ba_m12 m7hbbr_05ba_m22
      m7hbbr_05ba_m11Col m7hbbr_05ba_m12Col m7hbbr_05ba_m22Col
      m7hbbr_05ba_hsI m7hbbr_05ba_hσI m7hbbr_05ba_heI
      6 48 1 1796 256 1792 256 m7hbbr_05ba_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7hbbr_05ba_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hbbr_05ba_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hbbr_05ba_ev6_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m7hbbr_05ba_ev6_g0 :
    OnRect 32936 32960 88050 88095 64000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7hbbr_05ba_alpha 48 1 6
        1792 256 1796 256) :=
  m7hbbr_05ba_gEvenSeg 6 1792 256 (by decide) 1796 256 (by decide)
    m7hbbr_05ba_ev6_g0_boxes rfl m7hbbr_05ba_ev6_g0_ok

private theorem m7hbbr_05ba_od1_g0_0 :
    m7hbbr_05ba_odBoxOk 1
      ⟨3425, 3450, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od1_g0_1 :
    m7hbbr_05ba_odBoxOk 1
      ⟨3450, 3475, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od1_g0_2 :
    m7hbbr_05ba_odBoxOk 1
      ⟨3475, 3500, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od1_g0_3 :
    m7hbbr_05ba_odBoxOk 1
      ⟨3500, 3525, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od1_g0_4 :
    m7hbbr_05ba_odBoxOk 1
      ⟨3525, 3550, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od1_g0_5 :
    m7hbbr_05ba_odBoxOk 1
      ⟨3550, 3575, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od1_g0_6 :
    m7hbbr_05ba_odBoxOk 1
      ⟨3575, 3600, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od1_g0_7 :
    m7hbbr_05ba_odBoxOk 1
      ⟨3600, 3625, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od1_g0_8 :
    m7hbbr_05ba_odBoxOk 1
      ⟨3625, 3650, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od1_g0_9 :
    m7hbbr_05ba_odBoxOk 1
      ⟨3650, 3675, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od1_g0_10 :
    m7hbbr_05ba_odBoxOk 1
      ⟨3675, 3700, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od1_g0_11 :
    m7hbbr_05ba_odBoxOk 1
      ⟨3700, 3725, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od1_g0_12 :
    m7hbbr_05ba_odBoxOk 1
      ⟨3725, 3750, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od1_g0_13 :
    m7hbbr_05ba_odBoxOk 1
      ⟨3750, 3775, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od1_g0_14 :
    m7hbbr_05ba_odBoxOk 1
      ⟨3775, 3800, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od1_g0_15 :
    m7hbbr_05ba_odBoxOk 1
      ⟨3800, 3825, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def m7hbbr_05ba_od1_g0_boxes : List OddFastBox :=
  [⟨3425, 3450, 1024, 45, 11, 1, false⟩, ⟨3450, 3475, 1024, 45, 12, 1, false⟩,
   ⟨3475, 3500, 1024, 45, 12, 1, false⟩, ⟨3500, 3525, 1024, 45, 12, 1, false⟩,
   ⟨3525, 3550, 1024, 45, 13, 1, false⟩, ⟨3550, 3575, 1024, 45, 13, 1, false⟩,
   ⟨3575, 3600, 1024, 45, 14, 1, false⟩, ⟨3600, 3625, 1024, 45, 14, 1, false⟩,
   ⟨3625, 3650, 1024, 45, 14, 1, false⟩, ⟨3650, 3675, 1024, 45, 14, 1, false⟩,
   ⟨3675, 3700, 1024, 45, 14, 1, false⟩, ⟨3700, 3725, 1024, 45, 13, 1, false⟩,
   ⟨3725, 3750, 1024, 45, 12, 1, false⟩, ⟨3750, 3775, 1024, 45, 12, 1, false⟩,
   ⟨3775, 3800, 1024, 45, 12, 1, false⟩, ⟨3800, 3825, 1024, 45, 11, 1, false⟩]
private theorem m7hbbr_05ba_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 1 48 1 3825 1024 3425 1024 m7hbbr_05ba_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od1_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od1_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od1_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od1_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od1_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od1_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od1_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od1_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od1_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od1_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od1_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od1_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od1_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m7hbbr_05ba_od1_g0 :
    OnRect 32936 32960 88050 88095 64000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hbbr_05ba_alpha 48 1 1
        3425 1024 3825 1024) :=
  m7hbbr_05ba_gOddSeg 1 3425 1024 (by decide) 3825 1024 (by decide)
    m7hbbr_05ba_od1_g0_boxes rfl m7hbbr_05ba_od1_g0_ok

private theorem m7hbbr_05ba_od2_g0_0 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1645, 1661, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_1 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1661, 1677, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_2 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1677, 1693, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_3 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1693, 1709, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_4 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1709, 1725, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_5 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1725, 1741, 512, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_6 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1741, 1749, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_7 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1749, 1757, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_8 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1757, 1765, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_9 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1765, 1773, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_10 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1773, 1781, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_11 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1781, 1789, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_12 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1789, 1797, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_13 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1797, 1801, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_14 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1801, 1805, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_15 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1805, 1809, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_16 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1809, 1813, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_17 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1813, 1817, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_18 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1817, 1821, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_19 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1821, 1825, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_20 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1825, 1829, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_21 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1829, 1833, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_22 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1833, 1837, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_23 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1837, 1841, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_24 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1841, 1845, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_25 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1845, 1849, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_26 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1849, 1853, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_27 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1853, 1857, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_28 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1857, 1861, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_29 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1861, 1865, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_30 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1865, 1869, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_31 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1869, 1873, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_32 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1873, 1877, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_33 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1877, 1881, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_34 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1881, 1885, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_35 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1885, 1889, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_36 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1889, 1893, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_37 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1893, 1897, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_38 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1897, 1901, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_39 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1901, 1905, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_40 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1905, 1909, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_41 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1909, 1913, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_42 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1913, 1917, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_43 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1917, 1921, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_44 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1921, 1925, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_45 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1925, 1929, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_46 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1929, 1933, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_47 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1933, 1937, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_48 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1937, 1941, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_49 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1941, 1945, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_50 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1945, 1949, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_51 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1949, 1953, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_52 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1953, 1957, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_53 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1957, 1961, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_54 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1961, 1965, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_55 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1965, 1969, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_56 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1969, 1973, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_57 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1973, 1977, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_58 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1977, 1981, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_59 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1981, 1985, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_60 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1985, 1989, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_61 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1989, 1993, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_62 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1993, 1997, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_63 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1997, 2001, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_64 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2001, 2005, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_65 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2005, 2009, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_66 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2009, 2013, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_67 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2013, 2017, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_68 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2017, 2021, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_69 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2021, 2025, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_70 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2025, 2029, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_71 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2029, 2033, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_72 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2033, 2037, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_73 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2037, 2041, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_74 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2041, 2045, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_75 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2045, 2049, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_76 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2049, 2053, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_77 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2053, 2057, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_78 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2057, 2061, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_79 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2061, 2065, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_80 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2065, 2069, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_81 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2069, 2073, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_82 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2073, 2077, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_83 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2077, 2081, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_84 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2081, 2085, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_85 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2085, 2089, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_86 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2089, 2093, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_87 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2093, 2097, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_88 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2097, 2101, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_89 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2101, 2105, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_90 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2105, 2109, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_91 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2109, 2113, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_92 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2113, 2117, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_93 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2117, 2121, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_94 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2121, 2125, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_95 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2125, 2129, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_96 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2129, 2133, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_97 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2133, 2137, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_98 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2137, 2141, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_99 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2141, 2145, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_100 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2145, 2149, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_101 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2149, 2153, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_102 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2153, 2157, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_103 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2157, 2161, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_104 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2161, 2165, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_105 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2165, 2169, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_106 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2169, 2173, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_107 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2173, 2177, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_108 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2177, 2181, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_109 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2181, 2185, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_110 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2185, 2189, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_111 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2189, 2193, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_112 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2193, 2197, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_113 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2197, 2201, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_114 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2201, 2205, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_115 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2205, 2209, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_116 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2209, 2213, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_117 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2213, 2217, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_118 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2217, 2221, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_119 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2221, 2225, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_120 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2225, 2229, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_121 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2229, 2233, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_122 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2233, 2237, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_123 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2237, 2241, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_124 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2241, 2245, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_125 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2245, 2249, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_126 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2249, 2253, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_127 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2253, 2257, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_128 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2257, 2261, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_129 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2261, 2269, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_130 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2269, 2277, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_131 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2277, 2285, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_132 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2285, 2293, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_133 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2293, 2301, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_134 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2301, 2309, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_135 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2309, 2317, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_136 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2317, 2325, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_137 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2325, 2333, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_138 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2333, 2341, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_139 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2341, 2349, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_140 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2349, 2357, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_141 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2357, 2365, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_142 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2365, 2373, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_143 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2373, 2381, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_144 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2381, 2389, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_145 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2389, 2397, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_146 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2397, 2405, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_147 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2405, 2413, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_148 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2413, 2421, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_149 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2421, 2437, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_150 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2437, 2453, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_151 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2453, 2469, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_152 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2469, 2485, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_153 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2485, 2501, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_154 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2501, 2517, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_155 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2517, 2533, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_156 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2533, 2549, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_157 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2549, 2565, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_g0_158 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2565, 2581, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def m7hbbr_05ba_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨1645, 1661, 512, 45, 13, 1, true⟩, ⟨1661, 1677, 512, 45, 13, 1, true⟩,
   ⟨1677, 1693, 512, 45, 13, 1, true⟩, ⟨1693, 1709, 512, 45, 14, 1, true⟩,
   ⟨1709, 1725, 512, 45, 15, 1, true⟩, ⟨1725, 1741, 512, 45, 16, 1, true⟩,
   ⟨1741, 1749, 512, 45, 13, 1, true⟩, ⟨1749, 1757, 512, 45, 13, 1, true⟩,
   ⟨1757, 1765, 512, 45, 13, 1, true⟩, ⟨1765, 1773, 512, 45, 13, 1, true⟩,
   ⟨1773, 1781, 512, 45, 13, 1, true⟩, ⟨1781, 1789, 512, 45, 13, 1, true⟩,
   ⟨1789, 1797, 512, 45, 13, 1, true⟩, ⟨1797, 1801, 512, 45, 13, 1, false⟩,
   ⟨1801, 1805, 512, 45, 13, 1, false⟩, ⟨1805, 1809, 512, 45, 13, 1, false⟩,
   ⟨1809, 1813, 512, 45, 13, 1, false⟩, ⟨1813, 1817, 512, 45, 13, 1, false⟩,
   ⟨1817, 1821, 512, 45, 13, 1, false⟩, ⟨1821, 1825, 512, 45, 13, 1, false⟩,
   ⟨1825, 1829, 512, 45, 13, 1, false⟩, ⟨1829, 1833, 512, 45, 13, 1, false⟩,
   ⟨1833, 1837, 512, 45, 13, 1, false⟩, ⟨1837, 1841, 512, 45, 13, 1, false⟩,
   ⟨1841, 1845, 512, 45, 13, 1, false⟩, ⟨1845, 1849, 512, 45, 13, 1, false⟩,
   ⟨1849, 1853, 512, 45, 13, 1, false⟩, ⟨1853, 1857, 512, 45, 13, 1, false⟩,
   ⟨1857, 1861, 512, 45, 13, 1, false⟩, ⟨1861, 1865, 512, 45, 13, 1, false⟩,
   ⟨1865, 1869, 512, 45, 13, 1, false⟩, ⟨1869, 1873, 512, 45, 13, 1, false⟩,
   ⟨1873, 1877, 512, 45, 13, 1, false⟩, ⟨1877, 1881, 512, 45, 13, 1, false⟩,
   ⟨1881, 1885, 512, 45, 13, 1, false⟩, ⟨1885, 1889, 512, 45, 13, 1, false⟩,
   ⟨1889, 1893, 512, 45, 13, 1, false⟩, ⟨1893, 1897, 512, 45, 13, 1, false⟩,
   ⟨1897, 1901, 512, 45, 13, 1, false⟩, ⟨1901, 1905, 512, 45, 13, 1, false⟩,
   ⟨1905, 1909, 512, 45, 13, 1, false⟩, ⟨1909, 1913, 512, 45, 13, 1, false⟩,
   ⟨1913, 1917, 512, 45, 13, 1, false⟩, ⟨1917, 1921, 512, 45, 13, 1, false⟩,
   ⟨1921, 1925, 512, 45, 13, 1, false⟩, ⟨1925, 1929, 512, 45, 13, 1, false⟩,
   ⟨1929, 1933, 512, 45, 13, 1, false⟩, ⟨1933, 1937, 512, 45, 13, 1, false⟩,
   ⟨1937, 1941, 512, 45, 13, 1, false⟩, ⟨1941, 1945, 512, 45, 13, 1, false⟩,
   ⟨1945, 1949, 512, 45, 13, 1, false⟩, ⟨1949, 1953, 512, 45, 13, 1, false⟩,
   ⟨1953, 1957, 512, 45, 13, 1, false⟩, ⟨1957, 1961, 512, 45, 13, 1, false⟩,
   ⟨1961, 1965, 512, 45, 13, 1, false⟩, ⟨1965, 1969, 512, 45, 13, 1, false⟩,
   ⟨1969, 1973, 512, 45, 13, 1, false⟩, ⟨1973, 1977, 512, 45, 13, 1, false⟩,
   ⟨1977, 1981, 512, 45, 13, 1, false⟩, ⟨1981, 1985, 512, 45, 13, 1, false⟩]
private def m7hbbr_05ba_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨1985, 1989, 512, 45, 13, 1, false⟩, ⟨1989, 1993, 512, 45, 13, 1, false⟩,
   ⟨1993, 1997, 512, 45, 13, 1, false⟩, ⟨1997, 2001, 512, 45, 13, 1, false⟩,
   ⟨2001, 2005, 512, 45, 13, 1, false⟩, ⟨2005, 2009, 512, 45, 13, 1, false⟩,
   ⟨2009, 2013, 512, 45, 13, 1, false⟩, ⟨2013, 2017, 512, 45, 14, 1, false⟩,
   ⟨2017, 2021, 512, 45, 14, 1, false⟩, ⟨2021, 2025, 512, 45, 14, 1, false⟩,
   ⟨2025, 2029, 512, 45, 14, 1, false⟩, ⟨2029, 2033, 512, 45, 14, 1, false⟩,
   ⟨2033, 2037, 512, 45, 14, 1, false⟩, ⟨2037, 2041, 512, 45, 14, 1, false⟩,
   ⟨2041, 2045, 512, 45, 14, 1, false⟩, ⟨2045, 2049, 512, 45, 14, 1, false⟩,
   ⟨2049, 2053, 512, 44, 14, 1, false⟩, ⟨2053, 2057, 512, 44, 14, 1, false⟩,
   ⟨2057, 2061, 512, 44, 14, 1, false⟩, ⟨2061, 2065, 512, 44, 14, 1, false⟩,
   ⟨2065, 2069, 512, 44, 14, 1, false⟩, ⟨2069, 2073, 512, 44, 14, 1, false⟩,
   ⟨2073, 2077, 512, 44, 14, 1, false⟩, ⟨2077, 2081, 512, 44, 14, 1, false⟩,
   ⟨2081, 2085, 512, 44, 14, 1, false⟩, ⟨2085, 2089, 512, 44, 14, 1, false⟩,
   ⟨2089, 2093, 512, 44, 14, 1, false⟩, ⟨2093, 2097, 512, 44, 14, 1, false⟩,
   ⟨2097, 2101, 512, 44, 14, 1, false⟩, ⟨2101, 2105, 512, 44, 14, 1, false⟩,
   ⟨2105, 2109, 512, 44, 15, 1, false⟩, ⟨2109, 2113, 512, 44, 15, 1, false⟩,
   ⟨2113, 2117, 512, 44, 15, 1, false⟩, ⟨2117, 2121, 512, 44, 15, 1, false⟩,
   ⟨2121, 2125, 512, 44, 15, 1, false⟩, ⟨2125, 2129, 512, 44, 15, 1, false⟩,
   ⟨2129, 2133, 512, 44, 15, 1, false⟩, ⟨2133, 2137, 512, 44, 15, 1, false⟩,
   ⟨2137, 2141, 512, 44, 15, 1, false⟩, ⟨2141, 2145, 512, 44, 15, 1, false⟩,
   ⟨2145, 2149, 512, 44, 15, 1, false⟩, ⟨2149, 2153, 512, 44, 15, 1, false⟩,
   ⟨2153, 2157, 512, 44, 15, 1, false⟩, ⟨2157, 2161, 512, 44, 15, 1, false⟩,
   ⟨2161, 2165, 512, 44, 15, 1, false⟩, ⟨2165, 2169, 512, 44, 15, 1, false⟩,
   ⟨2169, 2173, 512, 44, 15, 1, false⟩, ⟨2173, 2177, 512, 44, 15, 1, false⟩,
   ⟨2177, 2181, 512, 44, 15, 1, false⟩, ⟨2181, 2185, 512, 44, 15, 1, false⟩,
   ⟨2185, 2189, 512, 44, 15, 1, false⟩, ⟨2189, 2193, 512, 44, 15, 1, false⟩,
   ⟨2193, 2197, 512, 44, 15, 1, false⟩, ⟨2197, 2201, 512, 44, 15, 1, false⟩,
   ⟨2201, 2205, 512, 44, 15, 1, false⟩, ⟨2205, 2209, 512, 44, 15, 1, false⟩,
   ⟨2209, 2213, 512, 44, 15, 1, false⟩, ⟨2213, 2217, 512, 44, 15, 1, false⟩,
   ⟨2217, 2221, 512, 44, 14, 1, false⟩, ⟨2221, 2225, 512, 44, 14, 1, false⟩]
private def m7hbbr_05ba_od2_g0_boxes_c2 : List OddFastBox :=
  [⟨2225, 2229, 512, 44, 14, 1, false⟩, ⟨2229, 2233, 512, 44, 14, 1, false⟩,
   ⟨2233, 2237, 512, 44, 14, 1, false⟩, ⟨2237, 2241, 512, 44, 14, 1, false⟩,
   ⟨2241, 2245, 512, 44, 14, 1, false⟩, ⟨2245, 2249, 512, 44, 14, 1, false⟩,
   ⟨2249, 2253, 512, 44, 13, 1, false⟩, ⟨2253, 2257, 512, 44, 13, 1, false⟩,
   ⟨2257, 2261, 512, 44, 13, 1, false⟩, ⟨2261, 2269, 512, 44, 15, 1, false⟩,
   ⟨2269, 2277, 512, 44, 15, 1, false⟩, ⟨2277, 2285, 512, 44, 14, 1, false⟩,
   ⟨2285, 2293, 512, 44, 14, 1, false⟩, ⟨2293, 2301, 512, 44, 14, 1, false⟩,
   ⟨2301, 2309, 512, 44, 13, 1, false⟩, ⟨2309, 2317, 512, 44, 13, 1, false⟩,
   ⟨2317, 2325, 512, 44, 13, 1, false⟩, ⟨2325, 2333, 512, 44, 13, 1, false⟩,
   ⟨2333, 2341, 512, 44, 13, 1, false⟩, ⟨2341, 2349, 512, 44, 13, 1, false⟩,
   ⟨2349, 2357, 512, 44, 13, 1, false⟩, ⟨2357, 2365, 512, 44, 13, 1, false⟩,
   ⟨2365, 2373, 512, 44, 12, 1, false⟩, ⟨2373, 2381, 512, 44, 12, 1, false⟩,
   ⟨2381, 2389, 512, 44, 12, 1, false⟩, ⟨2389, 2397, 512, 44, 12, 1, false⟩,
   ⟨2397, 2405, 512, 44, 12, 1, false⟩, ⟨2405, 2413, 512, 44, 12, 1, false⟩,
   ⟨2413, 2421, 512, 44, 12, 1, false⟩, ⟨2421, 2437, 512, 44, 14, 1, false⟩,
   ⟨2437, 2453, 512, 44, 13, 1, false⟩, ⟨2453, 2469, 512, 44, 13, 1, false⟩,
   ⟨2469, 2485, 512, 44, 13, 1, false⟩, ⟨2485, 2501, 512, 44, 12, 1, false⟩,
   ⟨2501, 2517, 512, 44, 12, 1, false⟩, ⟨2517, 2533, 512, 44, 12, 1, false⟩,
   ⟨2533, 2549, 512, 44, 12, 1, false⟩, ⟨2549, 2565, 512, 44, 11, 1, false⟩,
   ⟨2565, 2581, 512, 43, 11, 1, false⟩]
private def m7hbbr_05ba_od2_g0_boxes : List OddFastBox :=
  m7hbbr_05ba_od2_g0_boxes_c0 ++ m7hbbr_05ba_od2_g0_boxes_c1 ++ m7hbbr_05ba_od2_g0_boxes_c2
private theorem m7hbbr_05ba_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 2 48 1 2581 512
      1985 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 2 48 1 2581 512
      1645 512 (m7hbbr_05ba_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_59 <|
  hr
private theorem m7hbbr_05ba_od2_g0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 2 48 1 2581 512
      2225 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 2 48 1 2581 512
      1985 512 (m7hbbr_05ba_od2_g0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_116 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_117 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_118 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_119 <|
  hr
private theorem m7hbbr_05ba_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 2 48 1 2581 512
      2225 512 m7hbbr_05ba_od2_g0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_120 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_121 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_122 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_123 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_124 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_125 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_126 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_127 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_128 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_129 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_130 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_131 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_132 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_133 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_134 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_135 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_136 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_137 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_138 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_139 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_140 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_141 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_142 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_143 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_144 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_145 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_146 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_147 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_148 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_149 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_150 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_151 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_152 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_153 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_154 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_155 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_156 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_157 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od2_g0_158 <|
  checkOddSegFast_nil (by decide)
private theorem m7hbbr_05ba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 2 48 1 2581 512
      1645 512 m7hbbr_05ba_od2_g0_boxes = true :=
  m7hbbr_05ba_od2_g0_ok_s0 <|
  m7hbbr_05ba_od2_g0_ok_s1 <|
  m7hbbr_05ba_od2_g0_ok_last

private theorem m7hbbr_05ba_od2_g0 :
    OnRect 32936 32960 88050 88095 64000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hbbr_05ba_alpha 48 1 2
        1645 512 2581 512) :=
  m7hbbr_05ba_gOddSeg 2 1645 512 (by decide) 2581 512 (by decide)
    m7hbbr_05ba_od2_g0_boxes rfl m7hbbr_05ba_od2_g0_ok

private theorem m7hbbr_05ba_od3_g0_0 :
    m7hbbr_05ba_odBoxOk 3
      ⟨256, 257, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private def m7hbbr_05ba_od3_g0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 12, 1, true⟩]
private theorem m7hbbr_05ba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 3 48 1 257 64 256 64 m7hbbr_05ba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7hbbr_05ba_od3_g0 :
    OnRect 32936 32960 88050 88095 64000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hbbr_05ba_alpha 48 1 3
        256 64 257 64) :=
  m7hbbr_05ba_gOddSeg 3 256 64 (by decide) 257 64 (by decide)
    m7hbbr_05ba_od3_g0_boxes rfl m7hbbr_05ba_od3_g0_ok

private theorem m7hbbr_05ba_od3_g1_0 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4519, 4543, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_1 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4543, 4567, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_2 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4567, 4591, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_3 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4591, 4615, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_4 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4615, 4627, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_5 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4627, 4639, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_6 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4639, 4651, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_7 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4651, 4663, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_8 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4663, 4675, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_9 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4675, 4681, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_10 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4681, 4687, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_11 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4687, 4693, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_12 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4693, 4699, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_13 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4699, 4705, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_14 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4705, 4711, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_15 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4711, 4717, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_16 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4717, 4723, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_17 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4723, 4729, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_18 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4729, 4735, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_19 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4735, 4747, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_20 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4747, 4759, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_21 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4759, 4771, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_22 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4771, 4783, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_23 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4783, 4795, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_24 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4795, 4807, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_25 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4807, 4819, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_26 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4819, 4843, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_27 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4843, 4867, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_28 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4867, 4885, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od3_g1_29 :
    m7hbbr_05ba_odBoxOk 3
      ⟨4885, 4903, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7hbbr_05ba_od3_g1_boxes : List OddFastBox :=
  [⟨4519, 4543, 1024, 44, 12, 1, true⟩, ⟨4543, 4567, 1024, 44, 12, 1, true⟩,
   ⟨4567, 4591, 1024, 44, 13, 1, true⟩, ⟨4591, 4615, 1024, 44, 13, 1, true⟩,
   ⟨4615, 4627, 1024, 44, 13, 1, false⟩, ⟨4627, 4639, 1024, 44, 13, 1, false⟩,
   ⟨4639, 4651, 1024, 44, 14, 1, false⟩, ⟨4651, 4663, 1024, 44, 14, 1, false⟩,
   ⟨4663, 4675, 1024, 44, 15, 1, false⟩, ⟨4675, 4681, 1024, 50, 13, 1, false⟩,
   ⟨4681, 4687, 1024, 50, 14, 1, false⟩, ⟨4687, 4693, 1024, 50, 14, 1, false⟩,
   ⟨4693, 4699, 1024, 50, 14, 1, false⟩, ⟨4699, 4705, 1024, 50, 14, 1, false⟩,
   ⟨4705, 4711, 1024, 50, 14, 1, false⟩, ⟨4711, 4717, 1024, 50, 14, 1, false⟩,
   ⟨4717, 4723, 1024, 50, 14, 1, false⟩, ⟨4723, 4729, 1024, 50, 14, 1, false⟩,
   ⟨4729, 4735, 1024, 50, 13, 1, false⟩, ⟨4735, 4747, 1024, 44, 15, 1, false⟩,
   ⟨4747, 4759, 1024, 44, 14, 1, false⟩, ⟨4759, 4771, 1024, 44, 14, 1, false⟩,
   ⟨4771, 4783, 1024, 44, 13, 1, false⟩, ⟨4783, 4795, 1024, 44, 13, 1, false⟩,
   ⟨4795, 4807, 1024, 44, 12, 1, false⟩, ⟨4807, 4819, 1024, 44, 12, 1, false⟩,
   ⟨4819, 4843, 1024, 44, 14, 1, false⟩, ⟨4843, 4867, 1024, 44, 13, 1, false⟩,
   ⟨4867, 4885, 1024, 44, 12, 1, false⟩, ⟨4885, 4903, 1024, 44, 11, 1, false⟩]
private theorem m7hbbr_05ba_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 3 48 1 4903 1024 4519 1024 m7hbbr_05ba_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od3_g1_29 <|
  checkOddSegFast_nil (by decide)

private theorem m7hbbr_05ba_od3_g1 :
    OnRect 32936 32960 88050 88095 64000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hbbr_05ba_alpha 48 1 3
        4519 1024 4903 1024) :=
  m7hbbr_05ba_gOddSeg 3 4519 1024 (by decide) 4903 1024 (by decide)
    m7hbbr_05ba_od3_g1_boxes rfl m7hbbr_05ba_od3_g1_ok

private theorem m7hbbr_05ba_od4_g0_0 :
    m7hbbr_05ba_odBoxOk 4
      ⟨3052, 3063, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_1 :
    m7hbbr_05ba_odBoxOk 4
      ⟨3063, 3074, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_2 :
    m7hbbr_05ba_odBoxOk 4
      ⟨3074, 3085, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_3 :
    m7hbbr_05ba_odBoxOk 4
      ⟨3085, 3096, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_4 :
    m7hbbr_05ba_odBoxOk 4
      ⟨6192, 6203, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_5 :
    m7hbbr_05ba_odBoxOk 4
      ⟨6203, 6214, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_6 :
    m7hbbr_05ba_odBoxOk 4
      ⟨6214, 6225, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_7 :
    m7hbbr_05ba_odBoxOk 4
      ⟨6225, 6236, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_8 :
    m7hbbr_05ba_odBoxOk 4
      ⟨6236, 6247, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_9 :
    m7hbbr_05ba_odBoxOk 4
      ⟨6247, 6258, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_10 :
    m7hbbr_05ba_odBoxOk 4
      ⟨6258, 6269, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_11 :
    m7hbbr_05ba_odBoxOk 4
      ⟨6269, 6280, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_12 :
    m7hbbr_05ba_odBoxOk 4
      ⟨6280, 6291, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_13 :
    m7hbbr_05ba_odBoxOk 4
      ⟨6291, 6302, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_14 :
    m7hbbr_05ba_odBoxOk 4
      ⟨6302, 6313, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_15 :
    m7hbbr_05ba_odBoxOk 4
      ⟨6313, 6324, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_16 :
    m7hbbr_05ba_odBoxOk 4
      ⟨6324, 6335, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_17 :
    m7hbbr_05ba_odBoxOk 4
      ⟨6335, 6357, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_18 :
    m7hbbr_05ba_odBoxOk 4
      ⟨6357, 6379, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_19 :
    m7hbbr_05ba_odBoxOk 4
      ⟨6379, 6401, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_20 :
    m7hbbr_05ba_odBoxOk 4
      ⟨6401, 6423, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_21 :
    m7hbbr_05ba_odBoxOk 4
      ⟨12846, 12879, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_g0_22 :
    m7hbbr_05ba_odBoxOk 4
      ⟨12879, 12912, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m7hbbr_05ba_od4_g0_boxes : List OddFastBox :=
  [⟨3052, 3063, 512, 43, 11, 1, false⟩, ⟨3063, 3074, 512, 43, 12, 1, false⟩,
   ⟨3074, 3085, 512, 42, 13, 1, false⟩, ⟨3085, 3096, 512, 42, 13, 1, false⟩,
   ⟨6192, 6203, 1024, 42, 12, 1, false⟩, ⟨6203, 6214, 1024, 42, 12, 1, false⟩,
   ⟨6214, 6225, 1024, 42, 12, 1, false⟩, ⟨6225, 6236, 1024, 42, 12, 1, false⟩,
   ⟨6236, 6247, 1024, 42, 12, 1, false⟩, ⟨6247, 6258, 1024, 42, 12, 1, false⟩,
   ⟨6258, 6269, 1024, 42, 12, 1, false⟩, ⟨6269, 6280, 1024, 42, 12, 1, false⟩,
   ⟨6280, 6291, 1024, 42, 12, 1, false⟩, ⟨6291, 6302, 1024, 42, 12, 1, false⟩,
   ⟨6302, 6313, 1024, 42, 12, 1, false⟩, ⟨6313, 6324, 1024, 42, 12, 1, false⟩,
   ⟨6324, 6335, 1024, 42, 12, 1, false⟩, ⟨6335, 6357, 1024, 42, 14, 1, false⟩,
   ⟨6357, 6379, 1024, 42, 13, 1, false⟩, ⟨6379, 6401, 1024, 42, 12, 1, false⟩,
   ⟨6401, 6423, 1024, 42, 12, 1, false⟩, ⟨12846, 12879, 2048, 42, 11, 1, false⟩,
   ⟨12879, 12912, 2048, 42, 11, 1, false⟩]
private theorem m7hbbr_05ba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 4 48 1 12912 2048 3052 512 m7hbbr_05ba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od4_g0_22 <|
  checkOddSegFast_nil (by decide)

private theorem m7hbbr_05ba_od4_g0 :
    OnRect 32936 32960 88050 88095 64000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hbbr_05ba_alpha 48 1 4
        3052 512 12912 2048) :=
  m7hbbr_05ba_gOddSeg 4 3052 512 (by decide) 12912 2048 (by decide)
    m7hbbr_05ba_od4_g0_boxes rfl m7hbbr_05ba_od4_g0_ok

private theorem m7hbbr_05ba_od5_g0_0 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13242, 13271, 2048, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_1 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13271, 13300, 2048, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_2 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13300, 13329, 2048, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_3 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13329, 13358, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_4 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13358, 13387, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_5 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13387, 13416, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_6 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13416, 13445, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_7 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13445, 13474, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_8 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13474, 13503, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_9 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13503, 13532, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_10 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13532, 13561, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_11 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13561, 13590, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_12 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13590, 13619, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_13 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13619, 13648, 2048, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_14 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13648, 13677, 2048, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_15 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13677, 13706, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_16 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13706, 13735, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_17 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13735, 13764, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_18 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13764, 13793, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_19 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13793, 13822, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_20 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13822, 13851, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_21 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13851, 13880, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_22 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13880, 13909, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_23 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13909, 13938, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_24 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13938, 13967, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_25 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13967, 13996, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_26 :
    m7hbbr_05ba_odBoxOk 5
      ⟨13996, 14025, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_27 :
    m7hbbr_05ba_odBoxOk 5
      ⟨14025, 14054, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_28 :
    m7hbbr_05ba_odBoxOk 5
      ⟨14054, 14083, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_29 :
    m7hbbr_05ba_odBoxOk 5
      ⟨14083, 14112, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od5_g0_30 :
    m7hbbr_05ba_odBoxOk 5
      ⟨7056, 7085, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m7hbbr_05ba_od5_g0_boxes : List OddFastBox :=
  [⟨13242, 13271, 2048, 42, 11, 1, true⟩, ⟨13271, 13300, 2048, 42, 11, 1, true⟩,
   ⟨13300, 13329, 2048, 42, 11, 1, true⟩, ⟨13329, 13358, 2048, 42, 12, 1, false⟩,
   ⟨13358, 13387, 2048, 42, 12, 1, false⟩, ⟨13387, 13416, 2048, 42, 12, 1, false⟩,
   ⟨13416, 13445, 2048, 42, 12, 1, false⟩, ⟨13445, 13474, 2048, 42, 13, 1, false⟩,
   ⟨13474, 13503, 2048, 42, 13, 1, false⟩, ⟨13503, 13532, 2048, 42, 13, 1, false⟩,
   ⟨13532, 13561, 2048, 42, 14, 1, false⟩, ⟨13561, 13590, 2048, 42, 14, 1, false⟩,
   ⟨13590, 13619, 2048, 42, 14, 1, false⟩, ⟨13619, 13648, 2048, 42, 15, 1, false⟩,
   ⟨13648, 13677, 2048, 42, 15, 1, false⟩, ⟨13677, 13706, 2048, 42, 14, 1, false⟩,
   ⟨13706, 13735, 2048, 42, 14, 1, false⟩, ⟨13735, 13764, 2048, 42, 13, 1, false⟩,
   ⟨13764, 13793, 2048, 42, 13, 1, false⟩, ⟨13793, 13822, 2048, 42, 13, 1, false⟩,
   ⟨13822, 13851, 2048, 42, 12, 1, false⟩, ⟨13851, 13880, 2048, 42, 12, 1, false⟩,
   ⟨13880, 13909, 2048, 42, 12, 1, false⟩, ⟨13909, 13938, 2048, 42, 12, 1, false⟩,
   ⟨13938, 13967, 2048, 42, 11, 1, false⟩, ⟨13967, 13996, 2048, 42, 11, 1, false⟩,
   ⟨13996, 14025, 2048, 42, 11, 1, false⟩, ⟨14025, 14054, 2048, 42, 11, 1, false⟩,
   ⟨14054, 14083, 2048, 42, 11, 1, false⟩, ⟨14083, 14112, 2048, 42, 11, 1, false⟩,
   ⟨7056, 7085, 1024, 42, 13, 1, false⟩]
private theorem m7hbbr_05ba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 5 48 1 7085 1024 13242 2048 m7hbbr_05ba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od5_g0_30 <|
  checkOddSegFast_nil (by decide)

private theorem m7hbbr_05ba_od5_g0 :
    OnRect 32936 32960 88050 88095 64000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hbbr_05ba_alpha 48 1 5
        13242 2048 7085 1024) :=
  m7hbbr_05ba_gOddSeg 5 13242 2048 (by decide) 7085 1024 (by decide)
    m7hbbr_05ba_od5_g0_boxes rfl m7hbbr_05ba_od5_g0_ok

private theorem m7hbbr_05ba_od6_g0_0 :
    m7hbbr_05ba_odBoxOk 6
      ⟨7768, 7789, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_1 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15578, 15599, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_2 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15599, 15620, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_3 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15620, 15641, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_4 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15641, 15662, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_5 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15662, 15683, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_6 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15683, 15704, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_7 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15704, 15725, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_8 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15725, 15746, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_9 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15746, 15767, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_10 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15767, 15788, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_11 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15788, 15809, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_12 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15809, 15830, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_13 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15830, 15851, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_14 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15851, 15872, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_15 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15872, 15893, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_16 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15893, 15914, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_17 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15914, 15935, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_18 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15935, 15956, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_19 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15956, 15977, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_20 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15977, 15998, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_21 :
    m7hbbr_05ba_odBoxOk 6
      ⟨15998, 16019, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_22 :
    m7hbbr_05ba_odBoxOk 6
      ⟨16019, 16040, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_23 :
    m7hbbr_05ba_odBoxOk 6
      ⟨16040, 16061, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_24 :
    m7hbbr_05ba_odBoxOk 6
      ⟨16061, 16082, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_25 :
    m7hbbr_05ba_odBoxOk 6
      ⟨16082, 16103, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_26 :
    m7hbbr_05ba_odBoxOk 6
      ⟨16103, 16145, 2048, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_27 :
    m7hbbr_05ba_odBoxOk 6
      ⟨32290, 32353, 4096, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od6_g0_28 :
    m7hbbr_05ba_odBoxOk 6
      ⟨32353, 32416, 4096, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m7hbbr_05ba_od6_g0_boxes : List OddFastBox :=
  [⟨7768, 7789, 1024, 41, 13, 1, false⟩, ⟨15578, 15599, 2048, 41, 11, 1, false⟩,
   ⟨15599, 15620, 2048, 41, 11, 1, false⟩, ⟨15620, 15641, 2048, 41, 11, 1, false⟩,
   ⟨15641, 15662, 2048, 41, 11, 1, false⟩, ⟨15662, 15683, 2048, 41, 12, 1, false⟩,
   ⟨15683, 15704, 2048, 41, 12, 1, false⟩, ⟨15704, 15725, 2048, 41, 12, 1, false⟩,
   ⟨15725, 15746, 2048, 41, 12, 1, false⟩, ⟨15746, 15767, 2048, 41, 12, 1, false⟩,
   ⟨15767, 15788, 2048, 41, 12, 1, false⟩, ⟨15788, 15809, 2048, 41, 13, 1, false⟩,
   ⟨15809, 15830, 2048, 41, 13, 1, false⟩, ⟨15830, 15851, 2048, 41, 13, 1, false⟩,
   ⟨15851, 15872, 2048, 41, 13, 1, false⟩, ⟨15872, 15893, 2048, 41, 12, 1, false⟩,
   ⟨15893, 15914, 2048, 41, 12, 1, false⟩, ⟨15914, 15935, 2048, 41, 12, 1, false⟩,
   ⟨15935, 15956, 2048, 41, 12, 1, false⟩, ⟨15956, 15977, 2048, 41, 12, 1, false⟩,
   ⟨15977, 15998, 2048, 41, 12, 1, false⟩, ⟨15998, 16019, 2048, 41, 11, 1, false⟩,
   ⟨16019, 16040, 2048, 41, 11, 1, false⟩, ⟨16040, 16061, 2048, 41, 11, 1, false⟩,
   ⟨16061, 16082, 2048, 41, 11, 1, false⟩, ⟨16082, 16103, 2048, 41, 11, 1, false⟩,
   ⟨16103, 16145, 2048, 41, 14, 1, false⟩, ⟨32290, 32353, 4096, 41, 11, 1, false⟩,
   ⟨32353, 32416, 4096, 41, 11, 1, false⟩]
private theorem m7hbbr_05ba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 6 48 1 32416 4096 7768 1024 m7hbbr_05ba_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7hbbr_05ba_od6_g0_28 <|
  checkOddSegFast_nil (by decide)

private theorem m7hbbr_05ba_od6_g0 :
    OnRect 32936 32960 88050 88095 64000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hbbr_05ba_alpha 48 1 6
        7768 1024 32416 4096) :=
  m7hbbr_05ba_gOddSeg 6 7768 1024 (by decide) 32416 4096 (by decide)
    m7hbbr_05ba_od6_g0_boxes rfl m7hbbr_05ba_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
