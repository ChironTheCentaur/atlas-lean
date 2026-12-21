/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17bbbbaCore

/-!
# Tile-level gap boxes for `m7ba_17bbbba` (windows the parent `pcp054` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7ba_17bbbba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7ba_17bbbba_m11 m7ba_17bbbba_m12 m7ba_17bbbba_m22
      m7ba_17bbbba_m11Col m7ba_17bbbba_m12Col m7ba_17bbbba_m22Col
      m7ba_17bbbba_hsI m7ba_17bbbba_hσI m7ba_17bbbba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4117 4120 10670 10675 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7ba_17bbbba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7ba_17bbbba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7ba_17bbbba_m11 m7ba_17bbbba_m12 m7ba_17bbbba_m22
    m7ba_17bbbba_m11Col m7ba_17bbbba_m12Col m7ba_17bbbba_m22Col
    (by decide) (by decide) (by decide) m7ba_17bbbba_mat_ok
    m7ba_17bbbba_m11Col_ok m7ba_17bbbba_m12Col_ok m7ba_17bbbba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7ba_17bbbba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7ba_17bbbba_pPos m7ba_17bbbba_pNeg
      m7ba_17bbbba_pPosCol m7ba_17bbbba_pNegCol
      4117 4120 10670 10675 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4117 4120 10670 10675 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_17bbbba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7ba_17bbbba_δ0I.Mem s35_scale
      (((10670 + 10675 - (4117 + 4120) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7ba_17bbbba_hδI.Mem s35_scale
      (((10675 - 10670 + (4120 - 4117) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7ba_17bbbba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7ba_17bbbba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7ba_17bbbba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7ba_17bbbba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7ba_17bbbba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7ba_17bbbba_psi_ok
    m7ba_17bbbba_pPosCol_ok m7ba_17bbbba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7ba_17bbbba_ev2_g0_0 :
    m7ba_17bbbba_evBoxOk 2
      ⟨384, 385, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_ev2_g0_1 :
    m7ba_17bbbba_evBoxOk 2
      ⟨385, 386, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private def m7ba_17bbbba_ev2_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 7, 1⟩, ⟨385, 386, 128, 23, 6, 1⟩]
private theorem m7ba_17bbbba_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbba_m11 m7ba_17bbbba_m12 m7ba_17bbbba_m22
      m7ba_17bbbba_m11Col m7ba_17bbbba_m12Col m7ba_17bbbba_m22Col
      m7ba_17bbbba_hsI m7ba_17bbbba_hσI m7ba_17bbbba_heI
      2 48 1 386 128 384 128 m7ba_17bbbba_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7ba_17bbbba_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_17bbbba_ev2_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m7ba_17bbbba_ev2_g0 :
    OnRect 4117 4120 10670 10675 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7ba_17bbbba_alpha 48 1 2
        384 128 386 128) :=
  m7ba_17bbbba_gEvenSeg 2 384 128 (by decide) 386 128 (by decide)
    m7ba_17bbbba_ev2_g0_boxes rfl m7ba_17bbbba_ev2_g0_ok

private theorem m7ba_17bbbba_ev2_g1_0 :
    m7ba_17bbbba_evBoxOk 2
      ⟨5443, 5451, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_ev2_g1_1 :
    m7ba_17bbbba_evBoxOk 2
      ⟨5451, 5459, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_ev2_g1_2 :
    m7ba_17bbbba_evBoxOk 2
      ⟨5459, 5467, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_ev2_g1_3 :
    m7ba_17bbbba_evBoxOk 2
      ⟨5467, 5475, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_ev2_g1_4 :
    m7ba_17bbbba_evBoxOk 2
      ⟨5475, 5483, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_ev2_g1_5 :
    m7ba_17bbbba_evBoxOk 2
      ⟨5483, 5491, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_ev2_g1_6 :
    m7ba_17bbbba_evBoxOk 2
      ⟨5491, 5499, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_ev2_g1_7 :
    m7ba_17bbbba_evBoxOk 2
      ⟨5499, 5507, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private def m7ba_17bbbba_ev2_g1_boxes : List EvenFastBox :=
  [⟨5443, 5451, 1024, 22, 7, 1⟩, ⟨5451, 5459, 1024, 22, 7, 1⟩, ⟨5459, 5467, 1024, 22, 7, 1⟩,
   ⟨5467, 5475, 1024, 22, 7, 1⟩, ⟨5475, 5483, 1024, 22, 7, 1⟩, ⟨5483, 5491, 1024, 22, 7, 1⟩,
   ⟨5491, 5499, 1024, 22, 7, 1⟩, ⟨5499, 5507, 1024, 22, 7, 1⟩]
private theorem m7ba_17bbbba_ev2_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbba_m11 m7ba_17bbbba_m12 m7ba_17bbbba_m22
      m7ba_17bbbba_m11Col m7ba_17bbbba_m12Col m7ba_17bbbba_m22Col
      m7ba_17bbbba_hsI m7ba_17bbbba_hσI m7ba_17bbbba_heI
      2 48 1 5507 1024 5443 1024 m7ba_17bbbba_ev2_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7ba_17bbbba_ev2_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_17bbbba_ev2_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_17bbbba_ev2_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_17bbbba_ev2_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_17bbbba_ev2_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_17bbbba_ev2_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_17bbbba_ev2_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_17bbbba_ev2_g1_7 <|
  checkEvenSegFast_nil (by decide)

private theorem m7ba_17bbbba_ev2_g1 :
    OnRect 4117 4120 10670 10675 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7ba_17bbbba_alpha 48 1 2
        5443 1024 5507 1024) :=
  m7ba_17bbbba_gEvenSeg 2 5443 1024 (by decide) 5507 1024 (by decide)
    m7ba_17bbbba_ev2_g1_boxes rfl m7ba_17bbbba_ev2_g1_ok

private theorem m7ba_17bbbba_ev6_g0_0 :
    m7ba_17bbbba_evBoxOk 6
      ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_ev6_g0_1 :
    m7ba_17bbbba_evBoxOk 6
      ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_ev6_g0_2 :
    m7ba_17bbbba_evBoxOk 6
      ⟨1795, 1796, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private def m7ba_17bbbba_ev6_g0_boxes : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 7, 1⟩, ⟨1793, 1795, 256, 21, 6, 1⟩, ⟨1795, 1796, 256, 25, 5, 1⟩]
private theorem m7ba_17bbbba_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbba_m11 m7ba_17bbbba_m12 m7ba_17bbbba_m22
      m7ba_17bbbba_m11Col m7ba_17bbbba_m12Col m7ba_17bbbba_m22Col
      m7ba_17bbbba_hsI m7ba_17bbbba_hσI m7ba_17bbbba_heI
      6 48 1 1796 256 1792 256 m7ba_17bbbba_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7ba_17bbbba_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_17bbbba_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_17bbbba_ev6_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m7ba_17bbbba_ev6_g0 :
    OnRect 4117 4120 10670 10675 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7ba_17bbbba_alpha 48 1 6
        1792 256 1796 256) :=
  m7ba_17bbbba_gEvenSeg 6 1792 256 (by decide) 1796 256 (by decide)
    m7ba_17bbbba_ev6_g0_boxes rfl m7ba_17bbbba_ev6_g0_ok

private theorem m7ba_17bbbba_od2_g0_0 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1729, 1745, 512, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_1 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1745, 1761, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_2 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1761, 1777, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_3 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1777, 1785, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_4 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1785, 1793, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_5 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1793, 1801, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_6 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1801, 1809, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_7 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1809, 1817, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_8 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1817, 1825, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_9 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1825, 1833, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_10 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1833, 1841, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_11 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1841, 1849, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_12 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1849, 1857, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_13 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1857, 1865, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_14 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1865, 1873, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_15 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1873, 1881, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_16 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1881, 1889, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_17 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1889, 1897, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_18 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1897, 1905, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_19 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1905, 1913, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_20 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1913, 1921, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_21 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1921, 1929, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_22 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1929, 1937, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_23 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1937, 1945, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_24 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1945, 1953, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_25 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1953, 1961, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_26 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1961, 1969, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_27 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1969, 1985, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_28 :
    m7ba_17bbbba_odBoxOk 2
      ⟨1985, 2001, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_29 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2001, 2009, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_30 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2009, 2017, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_31 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2017, 2025, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_32 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2025, 2033, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_33 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2033, 2041, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_34 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2041, 2049, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_35 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2049, 2057, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_36 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2057, 2065, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_37 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2065, 2073, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_38 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2073, 2081, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_39 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2081, 2089, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_40 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2089, 2097, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_41 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2097, 2105, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_42 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2105, 2113, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_43 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2113, 2121, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_44 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2121, 2129, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_45 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2129, 2137, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_46 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2137, 2145, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_47 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2145, 2153, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_48 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2153, 2161, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_49 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2161, 2169, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_50 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2169, 2177, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_51 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2177, 2181, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_52 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2181, 2185, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_53 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2185, 2189, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_54 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2189, 2193, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_55 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2193, 2197, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_56 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2197, 2201, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_57 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2201, 2205, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_58 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2205, 2209, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_59 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2209, 2217, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_60 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2217, 2225, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_61 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2225, 2233, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_62 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2233, 2241, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_63 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2241, 2249, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_64 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2249, 2257, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_65 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2257, 2265, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_66 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2265, 2273, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_67 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2273, 2281, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_68 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2281, 2289, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_69 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2289, 2297, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_70 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2297, 2305, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_71 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2305, 2321, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_72 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2321, 2337, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_73 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2337, 2353, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_74 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2353, 2369, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od2_g0_75 :
    m7ba_17bbbba_odBoxOk 2
      ⟨2369, 2385, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7ba_17bbbba_od2_g0_boxes : List OddFastBox :=
  [⟨1729, 1745, 512, 45, 11, 1, true⟩, ⟨1745, 1761, 512, 45, 12, 1, true⟩,
   ⟨1761, 1777, 512, 45, 13, 1, true⟩, ⟨1777, 1785, 512, 45, 12, 1, true⟩,
   ⟨1785, 1793, 512, 45, 12, 1, true⟩, ⟨1793, 1801, 512, 45, 13, 1, false⟩,
   ⟨1801, 1809, 512, 45, 13, 1, false⟩, ⟨1809, 1817, 512, 45, 14, 1, false⟩,
   ⟨1817, 1825, 512, 45, 14, 1, false⟩, ⟨1825, 1833, 512, 45, 14, 1, false⟩,
   ⟨1833, 1841, 512, 45, 14, 1, false⟩, ⟨1841, 1849, 512, 45, 13, 1, false⟩,
   ⟨1849, 1857, 512, 45, 13, 1, false⟩, ⟨1857, 1865, 512, 45, 13, 1, false⟩,
   ⟨1865, 1873, 512, 45, 13, 1, false⟩, ⟨1873, 1881, 512, 45, 13, 1, false⟩,
   ⟨1881, 1889, 512, 45, 12, 1, false⟩, ⟨1889, 1897, 512, 45, 12, 1, false⟩,
   ⟨1897, 1905, 512, 45, 12, 1, false⟩, ⟨1905, 1913, 512, 45, 12, 1, false⟩,
   ⟨1913, 1921, 512, 45, 12, 1, false⟩, ⟨1921, 1929, 512, 45, 12, 1, false⟩,
   ⟨1929, 1937, 512, 45, 11, 1, false⟩, ⟨1937, 1945, 512, 45, 11, 1, false⟩,
   ⟨1945, 1953, 512, 45, 11, 1, false⟩, ⟨1953, 1961, 512, 45, 11, 1, false⟩,
   ⟨1961, 1969, 512, 45, 11, 1, false⟩, ⟨1969, 1985, 512, 45, 15, 1, false⟩,
   ⟨1985, 2001, 512, 45, 14, 1, false⟩, ⟨2001, 2009, 512, 45, 11, 1, false⟩,
   ⟨2009, 2017, 512, 45, 11, 1, false⟩, ⟨2017, 2025, 512, 45, 11, 1, false⟩,
   ⟨2025, 2033, 512, 45, 11, 1, false⟩, ⟨2033, 2041, 512, 45, 11, 1, false⟩,
   ⟨2041, 2049, 512, 45, 11, 1, false⟩, ⟨2049, 2057, 512, 44, 11, 1, false⟩,
   ⟨2057, 2065, 512, 44, 12, 1, false⟩, ⟨2065, 2073, 512, 44, 12, 1, false⟩,
   ⟨2073, 2081, 512, 44, 12, 1, false⟩, ⟨2081, 2089, 512, 44, 12, 1, false⟩,
   ⟨2089, 2097, 512, 44, 12, 1, false⟩, ⟨2097, 2105, 512, 44, 12, 1, false⟩,
   ⟨2105, 2113, 512, 44, 12, 1, false⟩, ⟨2113, 2121, 512, 44, 13, 1, false⟩,
   ⟨2121, 2129, 512, 44, 13, 1, false⟩, ⟨2129, 2137, 512, 44, 13, 1, false⟩,
   ⟨2137, 2145, 512, 44, 13, 1, false⟩, ⟨2145, 2153, 512, 44, 14, 1, false⟩,
   ⟨2153, 2161, 512, 44, 14, 1, false⟩, ⟨2161, 2169, 512, 44, 15, 1, false⟩,
   ⟨2169, 2177, 512, 44, 16, 1, false⟩, ⟨2177, 2181, 512, 44, 13, 1, false⟩,
   ⟨2181, 2185, 512, 44, 13, 1, false⟩, ⟨2185, 2189, 512, 44, 13, 1, false⟩,
   ⟨2189, 2193, 512, 44, 13, 1, false⟩, ⟨2193, 2197, 512, 44, 13, 1, false⟩,
   ⟨2197, 2201, 512, 44, 13, 1, false⟩, ⟨2201, 2205, 512, 44, 13, 1, false⟩,
   ⟨2205, 2209, 512, 44, 13, 1, false⟩, ⟨2209, 2217, 512, 44, 15, 1, false⟩,
   ⟨2217, 2225, 512, 44, 14, 1, false⟩, ⟨2225, 2233, 512, 44, 14, 1, false⟩,
   ⟨2233, 2241, 512, 44, 13, 1, false⟩, ⟨2241, 2249, 512, 44, 13, 1, false⟩,
   ⟨2249, 2257, 512, 44, 13, 1, false⟩, ⟨2257, 2265, 512, 44, 12, 1, false⟩,
   ⟨2265, 2273, 512, 44, 12, 1, false⟩, ⟨2273, 2281, 512, 44, 12, 1, false⟩,
   ⟨2281, 2289, 512, 44, 11, 1, false⟩, ⟨2289, 2297, 512, 44, 11, 1, false⟩,
   ⟨2297, 2305, 512, 44, 11, 1, false⟩, ⟨2305, 2321, 512, 44, 14, 1, false⟩,
   ⟨2321, 2337, 512, 44, 13, 1, false⟩, ⟨2337, 2353, 512, 44, 12, 1, false⟩,
   ⟨2353, 2369, 512, 44, 11, 1, false⟩, ⟨2369, 2385, 512, 44, 11, 1, false⟩]
private theorem m7ba_17bbbba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbba_pPos m7ba_17bbbba_pNeg m7ba_17bbbba_pPosCol m7ba_17bbbba_pNegCol
      4117 4120 10670 10675 8000 2 48 1 2385 512 1729 512 m7ba_17bbbba_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od2_g0_75 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_17bbbba_od2_g0 :
    OnRect 4117 4120 10670 10675 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_17bbbba_alpha 48 1 2
        1729 512 2385 512) :=
  m7ba_17bbbba_gOddSeg 2 1729 512 (by decide) 2385 512 (by decide)
    m7ba_17bbbba_od2_g0_boxes rfl m7ba_17bbbba_od2_g0_ok

private theorem m7ba_17bbbba_od3_g0_0 :
    m7ba_17bbbba_odBoxOk 3
      ⟨4724, 4761, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_1 :
    m7ba_17bbbba_odBoxOk 3
      ⟨4761, 4798, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_2 :
    m7ba_17bbbba_odBoxOk 3
      ⟨4798, 4835, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_3 :
    m7ba_17bbbba_odBoxOk 3
      ⟨9670, 9707, 2048, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_4 :
    m7ba_17bbbba_odBoxOk 3
      ⟨9707, 9744, 2048, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_5 :
    m7ba_17bbbba_odBoxOk 3
      ⟨9744, 9781, 2048, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_6 :
    m7ba_17bbbba_odBoxOk 3
      ⟨9781, 9818, 2048, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_7 :
    m7ba_17bbbba_odBoxOk 3
      ⟨9818, 9855, 2048, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_8 :
    m7ba_17bbbba_odBoxOk 3
      ⟨9855, 9892, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_9 :
    m7ba_17bbbba_odBoxOk 3
      ⟨9892, 9929, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_10 :
    m7ba_17bbbba_odBoxOk 3
      ⟨9929, 9966, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_11 :
    m7ba_17bbbba_odBoxOk 3
      ⟨9966, 10003, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_12 :
    m7ba_17bbbba_odBoxOk 3
      ⟨10003, 10040, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_13 :
    m7ba_17bbbba_odBoxOk 3
      ⟨10040, 10077, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_14 :
    m7ba_17bbbba_odBoxOk 3
      ⟨10077, 10114, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_15 :
    m7ba_17bbbba_odBoxOk 3
      ⟨10114, 10151, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_16 :
    m7ba_17bbbba_odBoxOk 3
      ⟨10151, 10188, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_17 :
    m7ba_17bbbba_odBoxOk 3
      ⟨10188, 10225, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_18 :
    m7ba_17bbbba_odBoxOk 3
      ⟨10225, 10262, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_19 :
    m7ba_17bbbba_odBoxOk 3
      ⟨10262, 10299, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_20 :
    m7ba_17bbbba_odBoxOk 3
      ⟨10299, 10336, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_21 :
    m7ba_17bbbba_odBoxOk 3
      ⟨10336, 10373, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_22 :
    m7ba_17bbbba_odBoxOk 3
      ⟨10373, 10410, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_23 :
    m7ba_17bbbba_odBoxOk 3
      ⟨10410, 10447, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_24 :
    m7ba_17bbbba_odBoxOk 3
      ⟨10447, 10484, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_25 :
    m7ba_17bbbba_odBoxOk 3
      ⟨10484, 10521, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_26 :
    m7ba_17bbbba_odBoxOk 3
      ⟨10521, 10595, 2048, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od3_g0_27 :
    m7ba_17bbbba_odBoxOk 3
      ⟨10595, 10632, 2048, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m7ba_17bbbba_od3_g0_boxes : List OddFastBox :=
  [⟨4724, 4761, 1024, 44, 13, 1, false⟩, ⟨4761, 4798, 1024, 44, 13, 1, false⟩,
   ⟨4798, 4835, 1024, 44, 14, 1, false⟩, ⟨9670, 9707, 2048, 44, 11, 1, false⟩,
   ⟨9707, 9744, 2048, 44, 11, 1, false⟩, ⟨9744, 9781, 2048, 44, 11, 1, false⟩,
   ⟨9781, 9818, 2048, 44, 11, 1, false⟩, ⟨9818, 9855, 2048, 44, 11, 1, false⟩,
   ⟨9855, 9892, 2048, 44, 12, 1, false⟩, ⟨9892, 9929, 2048, 44, 12, 1, false⟩,
   ⟨9929, 9966, 2048, 44, 12, 1, false⟩, ⟨9966, 10003, 2048, 44, 12, 1, false⟩,
   ⟨10003, 10040, 2048, 44, 12, 1, false⟩, ⟨10040, 10077, 2048, 44, 12, 1, false⟩,
   ⟨10077, 10114, 2048, 44, 12, 1, false⟩, ⟨10114, 10151, 2048, 44, 12, 1, false⟩,
   ⟨10151, 10188, 2048, 44, 12, 1, false⟩, ⟨10188, 10225, 2048, 44, 12, 1, false⟩,
   ⟨10225, 10262, 2048, 44, 12, 1, false⟩, ⟨10262, 10299, 2048, 43, 12, 1, false⟩,
   ⟨10299, 10336, 2048, 43, 12, 1, false⟩, ⟨10336, 10373, 2048, 43, 12, 1, false⟩,
   ⟨10373, 10410, 2048, 43, 12, 1, false⟩, ⟨10410, 10447, 2048, 43, 11, 1, false⟩,
   ⟨10447, 10484, 2048, 43, 11, 1, false⟩, ⟨10484, 10521, 2048, 43, 11, 1, false⟩,
   ⟨10521, 10595, 2048, 43, 14, 1, false⟩, ⟨10595, 10632, 2048, 43, 10, 1, false⟩]
private theorem m7ba_17bbbba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbba_pPos m7ba_17bbbba_pNeg m7ba_17bbbba_pPosCol m7ba_17bbbba_pNegCol
      4117 4120 10670 10675 8000 3 48 1 10632 2048 4724 1024 m7ba_17bbbba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od3_g0_27 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_17bbbba_od3_g0 :
    OnRect 4117 4120 10670 10675 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_17bbbba_alpha 48 1 3
        4724 1024 10632 2048) :=
  m7ba_17bbbba_gOddSeg 3 4724 1024 (by decide) 10632 2048 (by decide)
    m7ba_17bbbba_od3_g0_boxes rfl m7ba_17bbbba_od3_g0_ok

private theorem m7ba_17bbbba_od4_g0_0 :
    m7ba_17bbbba_odBoxOk 4
      ⟨6149, 6169, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od4_g0_1 :
    m7ba_17bbbba_odBoxOk 4
      ⟨6169, 6179, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od4_g0_2 :
    m7ba_17bbbba_odBoxOk 4
      ⟨6179, 6189, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od4_g0_3 :
    m7ba_17bbbba_odBoxOk 4
      ⟨6189, 6199, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od4_g0_4 :
    m7ba_17bbbba_odBoxOk 4
      ⟨6199, 6209, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od4_g0_5 :
    m7ba_17bbbba_odBoxOk 4
      ⟨6209, 6219, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od4_g0_6 :
    m7ba_17bbbba_odBoxOk 4
      ⟨6219, 6229, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od4_g0_7 :
    m7ba_17bbbba_odBoxOk 4
      ⟨6229, 6239, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od4_g0_8 :
    m7ba_17bbbba_odBoxOk 4
      ⟨6239, 6249, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od4_g0_9 :
    m7ba_17bbbba_odBoxOk 4
      ⟨6249, 6259, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od4_g0_10 :
    m7ba_17bbbba_odBoxOk 4
      ⟨6259, 6279, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od4_g0_11 :
    m7ba_17bbbba_odBoxOk 4
      ⟨6279, 6294, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od4_g0_12 :
    m7ba_17bbbba_odBoxOk 4
      ⟨6294, 6309, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m7ba_17bbbba_od4_g0_boxes : List OddFastBox :=
  [⟨6149, 6169, 1024, 42, 12, 1, false⟩, ⟨6169, 6179, 1024, 42, 11, 1, false⟩,
   ⟨6179, 6189, 1024, 42, 12, 1, false⟩, ⟨6189, 6199, 1024, 42, 12, 1, false⟩,
   ⟨6199, 6209, 1024, 42, 13, 1, false⟩, ⟨6209, 6219, 1024, 42, 14, 1, false⟩,
   ⟨6219, 6229, 1024, 42, 14, 1, false⟩, ⟨6229, 6239, 1024, 42, 14, 1, false⟩,
   ⟨6239, 6249, 1024, 42, 13, 1, false⟩, ⟨6249, 6259, 1024, 42, 12, 1, false⟩,
   ⟨6259, 6279, 1024, 42, 14, 1, false⟩, ⟨6279, 6294, 1024, 42, 11, 1, false⟩,
   ⟨6294, 6309, 1024, 42, 11, 1, false⟩]
private theorem m7ba_17bbbba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbba_pPos m7ba_17bbbba_pNeg m7ba_17bbbba_pPosCol m7ba_17bbbba_pNegCol
      4117 4120 10670 10675 8000 4 48 1 6309 1024 6149 1024 m7ba_17bbbba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od4_g0_12 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_17bbbba_od4_g0 :
    OnRect 4117 4120 10670 10675 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_17bbbba_alpha 48 1 4
        6149 1024 6309 1024) :=
  m7ba_17bbbba_gOddSeg 4 6149 1024 (by decide) 6309 1024 (by decide)
    m7ba_17bbbba_od4_g0_boxes rfl m7ba_17bbbba_od4_g0_ok

private theorem m7ba_17bbbba_od5_g0_0 :
    m7ba_17bbbba_odBoxOk 5
      ⟨7242, 7257, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od5_g0_1 :
    m7ba_17bbbba_odBoxOk 5
      ⟨7257, 7272, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od5_g0_2 :
    m7ba_17bbbba_odBoxOk 5
      ⟨7272, 7287, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od5_g0_3 :
    m7ba_17bbbba_odBoxOk 5
      ⟨7287, 7302, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od5_g0_4 :
    m7ba_17bbbba_odBoxOk 5
      ⟨7302, 7317, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od5_g0_5 :
    m7ba_17bbbba_odBoxOk 5
      ⟨7317, 7332, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od5_g0_6 :
    m7ba_17bbbba_odBoxOk 5
      ⟨7332, 7347, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od5_g0_7 :
    m7ba_17bbbba_odBoxOk 5
      ⟨7347, 7362, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od5_g0_8 :
    m7ba_17bbbba_odBoxOk 5
      ⟨7362, 7377, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od5_g0_9 :
    m7ba_17bbbba_odBoxOk 5
      ⟨7377, 7392, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od5_g0_10 :
    m7ba_17bbbba_odBoxOk 5
      ⟨7392, 7407, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od5_g0_11 :
    m7ba_17bbbba_odBoxOk 5
      ⟨7407, 7422, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od5_g0_12 :
    m7ba_17bbbba_odBoxOk 5
      ⟨7422, 7437, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od5_g0_13 :
    m7ba_17bbbba_odBoxOk 5
      ⟨7437, 7452, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od5_g0_14 :
    m7ba_17bbbba_odBoxOk 5
      ⟨7452, 7467, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od5_g0_15 :
    m7ba_17bbbba_odBoxOk 5
      ⟨7467, 7482, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m7ba_17bbbba_od5_g0_boxes : List OddFastBox :=
  [⟨7242, 7257, 1024, 41, 11, 1, false⟩, ⟨7257, 7272, 1024, 41, 11, 1, false⟩,
   ⟨7272, 7287, 1024, 41, 11, 1, false⟩, ⟨7287, 7302, 1024, 41, 12, 1, false⟩,
   ⟨7302, 7317, 1024, 41, 12, 1, false⟩, ⟨7317, 7332, 1024, 41, 12, 1, false⟩,
   ⟨7332, 7347, 1024, 41, 13, 1, false⟩, ⟨7347, 7362, 1024, 41, 13, 1, false⟩,
   ⟨7362, 7377, 1024, 41, 13, 1, false⟩, ⟨7377, 7392, 1024, 41, 13, 1, false⟩,
   ⟨7392, 7407, 1024, 41, 13, 1, false⟩, ⟨7407, 7422, 1024, 41, 12, 1, false⟩,
   ⟨7422, 7437, 1024, 41, 12, 1, false⟩, ⟨7437, 7452, 1024, 41, 11, 1, false⟩,
   ⟨7452, 7467, 1024, 41, 11, 1, false⟩, ⟨7467, 7482, 1024, 41, 11, 1, false⟩]
private theorem m7ba_17bbbba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbba_pPos m7ba_17bbbba_pNeg m7ba_17bbbba_pPosCol m7ba_17bbbba_pNegCol
      4117 4120 10670 10675 8000 5 48 1 7482 1024 7242 1024 m7ba_17bbbba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od5_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_17bbbba_od5_g0 :
    OnRect 4117 4120 10670 10675 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_17bbbba_alpha 48 1 5
        7242 1024 7482 1024) :=
  m7ba_17bbbba_gOddSeg 5 7242 1024 (by decide) 7482 1024 (by decide)
    m7ba_17bbbba_od5_g0_boxes rfl m7ba_17bbbba_od5_g0_ok

private theorem m7ba_17bbbba_od6_g0_0 :
    m7ba_17bbbba_odBoxOk 6
      ⟨3821, 3829, 512, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_g0_1 :
    m7ba_17bbbba_odBoxOk 6
      ⟨3829, 3837, 512, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_g0_2 :
    m7ba_17bbbba_odBoxOk 6
      ⟨3837, 3845, 512, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_g0_3 :
    m7ba_17bbbba_odBoxOk 6
      ⟨3845, 3853, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m7ba_17bbbba_od6_g0_boxes : List OddFastBox :=
  [⟨3821, 3829, 512, 41, 12, 1, true⟩, ⟨3829, 3837, 512, 41, 12, 1, true⟩,
   ⟨3837, 3845, 512, 41, 12, 1, true⟩, ⟨3845, 3853, 512, 41, 12, 1, false⟩]
private theorem m7ba_17bbbba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbba_pPos m7ba_17bbbba_pNeg m7ba_17bbbba_pPosCol m7ba_17bbbba_pNegCol
      4117 4120 10670 10675 8000 6 48 1 3853 512 3821 512 m7ba_17bbbba_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17bbbba_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_17bbbba_od6_g0 :
    OnRect 4117 4120 10670 10675 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_17bbbba_alpha 48 1 6
        3821 512 3853 512) :=
  m7ba_17bbbba_gOddSeg 6 3821 512 (by decide) 3853 512 (by decide)
    m7ba_17bbbba_od6_g0_boxes rfl m7ba_17bbbba_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
