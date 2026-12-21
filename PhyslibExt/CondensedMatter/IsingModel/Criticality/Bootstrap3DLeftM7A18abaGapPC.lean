/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A18abaCore

/-!
# Tile-level gap boxes for `m7a_18aba` (windows the parent `pcp063` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_18aba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_18aba_m11 m7a_18aba_m12 m7a_18aba_m22
      m7a_18aba_m11Col m7a_18aba_m12Col m7a_18aba_m22Col
      m7a_18aba_hsI m7a_18aba_hσI m7a_18aba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 4800 4805 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_18aba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_18aba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_18aba_m11 m7a_18aba_m12 m7a_18aba_m22
    m7a_18aba_m11Col m7a_18aba_m12Col m7a_18aba_m22Col
    (by decide) (by decide) (by decide) m7a_18aba_mat_ok
    m7a_18aba_m11Col_ok m7a_18aba_m12Col_ok m7a_18aba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_18aba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_18aba_pPos m7a_18aba_pNeg
      m7a_18aba_pPosCol m7a_18aba_pNegCol
      2057 2060 4800 4805 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 4800 4805 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_18aba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_18aba_δ0I.Mem s35_scale
      (((4800 + 4805 - (2057 + 2060) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_18aba_hδI.Mem s35_scale
      (((4805 - 4800 + (2060 - 2057) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_18aba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_18aba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_18aba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_18aba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_18aba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_18aba_psi_ok
    m7a_18aba_pPosCol_ok m7a_18aba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_18aba_ev4_g0_0 :
    m7a_18aba_evBoxOk 4
      ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_g0_1 :
    m7a_18aba_evBoxOk 4
      ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_g0_2 :
    m7a_18aba_evBoxOk 4
      ⟨1283, 1284, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private def m7a_18aba_ev4_g0_boxes : List EvenFastBox :=
  [⟨1280, 1281, 256, 26, 7, 1⟩, ⟨1281, 1283, 256, 22, 6, 1⟩, ⟨1283, 1284, 256, 26, 6, 1⟩]
private theorem m7a_18aba_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7a_18aba_m11 m7a_18aba_m12 m7a_18aba_m22
      m7a_18aba_m11Col m7a_18aba_m12Col m7a_18aba_m22Col
      m7a_18aba_hsI m7a_18aba_hσI m7a_18aba_heI
      4 48 1 1284 256 1280 256 m7a_18aba_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7a_18aba_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7a_18aba_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m7a_18aba_ev4_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m7a_18aba_ev4_g0 :
    OnRect 2057 2060 4800 4805 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_18aba_alpha 48 1 4
        1280 256 1284 256) :=
  m7a_18aba_gEvenSeg 4 1280 256 (by decide) 1284 256 (by decide)
    m7a_18aba_ev4_g0_boxes rfl m7a_18aba_ev4_g0_ok

private theorem m7a_18aba_od2_g0_0 :
    m7a_18aba_odBoxOk 2
      ⟨1663, 1679, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_1 :
    m7a_18aba_odBoxOk 2
      ⟨1679, 1695, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_2 :
    m7a_18aba_odBoxOk 2
      ⟨1695, 1711, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_3 :
    m7a_18aba_odBoxOk 2
      ⟨1711, 1727, 512, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_4 :
    m7a_18aba_odBoxOk 2
      ⟨1727, 1735, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_5 :
    m7a_18aba_odBoxOk 2
      ⟨1735, 1743, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_6 :
    m7a_18aba_odBoxOk 2
      ⟨1743, 1751, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_7 :
    m7a_18aba_odBoxOk 2
      ⟨1751, 1755, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_8 :
    m7a_18aba_odBoxOk 2
      ⟨1755, 1759, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_9 :
    m7a_18aba_odBoxOk 2
      ⟨1759, 1763, 512, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_10 :
    m7a_18aba_odBoxOk 2
      ⟨1763, 1767, 512, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_11 :
    m7a_18aba_odBoxOk 2
      ⟨1767, 1771, 512, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_12 :
    m7a_18aba_odBoxOk 2
      ⟨1771, 1775, 512, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_13 :
    m7a_18aba_odBoxOk 2
      ⟨1775, 1779, 512, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_14 :
    m7a_18aba_odBoxOk 2
      ⟨1779, 1783, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_15 :
    m7a_18aba_odBoxOk 2
      ⟨1783, 1791, 512, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_16 :
    m7a_18aba_odBoxOk 2
      ⟨1791, 1799, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_17 :
    m7a_18aba_odBoxOk 2
      ⟨1799, 1803, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_18 :
    m7a_18aba_odBoxOk 2
      ⟨1803, 1811, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_19 :
    m7a_18aba_odBoxOk 2
      ⟨1811, 1819, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_20 :
    m7a_18aba_odBoxOk 2
      ⟨1819, 1827, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_21 :
    m7a_18aba_odBoxOk 2
      ⟨1827, 1835, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_22 :
    m7a_18aba_odBoxOk 2
      ⟨1835, 1843, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_23 :
    m7a_18aba_odBoxOk 2
      ⟨1843, 1851, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_24 :
    m7a_18aba_odBoxOk 2
      ⟨1851, 1859, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_25 :
    m7a_18aba_odBoxOk 2
      ⟨1859, 1867, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_26 :
    m7a_18aba_odBoxOk 2
      ⟨1867, 1883, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_27 :
    m7a_18aba_odBoxOk 2
      ⟨1883, 1899, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_28 :
    m7a_18aba_odBoxOk 2
      ⟨1899, 1915, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_29 :
    m7a_18aba_odBoxOk 2
      ⟨1915, 1931, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_30 :
    m7a_18aba_odBoxOk 2
      ⟨1931, 1947, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_31 :
    m7a_18aba_odBoxOk 2
      ⟨1947, 1963, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_32 :
    m7a_18aba_odBoxOk 2
      ⟨1963, 1979, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_33 :
    m7a_18aba_odBoxOk 2
      ⟨1979, 1995, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_34 :
    m7a_18aba_odBoxOk 2
      ⟨1995, 2011, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_35 :
    m7a_18aba_odBoxOk 2
      ⟨2011, 2027, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_36 :
    m7a_18aba_odBoxOk 2
      ⟨2027, 2043, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_37 :
    m7a_18aba_odBoxOk 2
      ⟨2043, 2059, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_38 :
    m7a_18aba_odBoxOk 2
      ⟨2059, 2075, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_39 :
    m7a_18aba_odBoxOk 2
      ⟨2075, 2091, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_40 :
    m7a_18aba_odBoxOk 2
      ⟨2091, 2107, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_41 :
    m7a_18aba_odBoxOk 2
      ⟨2107, 2123, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_42 :
    m7a_18aba_odBoxOk 2
      ⟨2123, 2139, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_43 :
    m7a_18aba_odBoxOk 2
      ⟨2139, 2155, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_44 :
    m7a_18aba_odBoxOk 2
      ⟨2155, 2171, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_45 :
    m7a_18aba_odBoxOk 2
      ⟨2171, 2187, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_46 :
    m7a_18aba_odBoxOk 2
      ⟨2187, 2203, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_47 :
    m7a_18aba_odBoxOk 2
      ⟨2203, 2219, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_48 :
    m7a_18aba_odBoxOk 2
      ⟨2219, 2235, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_49 :
    m7a_18aba_odBoxOk 2
      ⟨2235, 2251, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_50 :
    m7a_18aba_odBoxOk 2
      ⟨2251, 2267, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_51 :
    m7a_18aba_odBoxOk 2
      ⟨2267, 2299, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od2_g0_52 :
    m7a_18aba_odBoxOk 2
      ⟨2299, 2327, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_18aba_od2_g0_boxes : List OddFastBox :=
  [⟨1663, 1679, 512, 45, 12, 1, true⟩, ⟨1679, 1695, 512, 45, 13, 1, true⟩,
   ⟨1695, 1711, 512, 45, 13, 1, true⟩, ⟨1711, 1727, 512, 45, 16, 1, true⟩,
   ⟨1727, 1735, 512, 45, 13, 1, true⟩, ⟨1735, 1743, 512, 45, 14, 1, true⟩,
   ⟨1743, 1751, 512, 45, 15, 1, true⟩, ⟨1751, 1755, 512, 45, 15, 1, true⟩,
   ⟨1755, 1759, 512, 45, 15, 1, true⟩, ⟨1759, 1763, 512, 45, 17, 1, true⟩,
   ⟨1763, 1767, 512, 45, 15, 4, true⟩, ⟨1767, 1771, 512, 45, 15, 4, true⟩,
   ⟨1771, 1775, 512, 45, 15, 4, true⟩, ⟨1775, 1779, 512, 45, 17, 1, true⟩,
   ⟨1779, 1783, 512, 45, 15, 1, true⟩, ⟨1783, 1791, 512, 45, 15, 4, true⟩,
   ⟨1791, 1799, 512, 45, 15, 1, true⟩, ⟨1799, 1803, 512, 45, 13, 1, false⟩,
   ⟨1803, 1811, 512, 45, 15, 1, false⟩, ⟨1811, 1819, 512, 45, 14, 1, false⟩,
   ⟨1819, 1827, 512, 45, 13, 1, false⟩, ⟨1827, 1835, 512, 45, 13, 1, false⟩,
   ⟨1835, 1843, 512, 45, 12, 1, false⟩, ⟨1843, 1851, 512, 45, 12, 1, false⟩,
   ⟨1851, 1859, 512, 45, 12, 1, false⟩, ⟨1859, 1867, 512, 45, 12, 1, false⟩,
   ⟨1867, 1883, 512, 45, 14, 1, false⟩, ⟨1883, 1899, 512, 45, 13, 1, false⟩,
   ⟨1899, 1915, 512, 45, 12, 1, false⟩, ⟨1915, 1931, 512, 45, 12, 1, false⟩,
   ⟨1931, 1947, 512, 45, 11, 1, false⟩, ⟨1947, 1963, 512, 45, 11, 1, false⟩,
   ⟨1963, 1979, 512, 45, 11, 1, false⟩, ⟨1979, 1995, 512, 45, 11, 1, false⟩,
   ⟨1995, 2011, 512, 45, 11, 1, false⟩, ⟨2011, 2027, 512, 45, 11, 1, false⟩,
   ⟨2027, 2043, 512, 45, 11, 1, false⟩, ⟨2043, 2059, 512, 45, 11, 1, false⟩,
   ⟨2059, 2075, 512, 44, 11, 1, false⟩, ⟨2075, 2091, 512, 44, 11, 1, false⟩,
   ⟨2091, 2107, 512, 44, 11, 1, false⟩, ⟨2107, 2123, 512, 44, 11, 1, false⟩,
   ⟨2123, 2139, 512, 44, 11, 1, false⟩, ⟨2139, 2155, 512, 44, 11, 1, false⟩,
   ⟨2155, 2171, 512, 44, 11, 1, false⟩, ⟨2171, 2187, 512, 44, 11, 1, false⟩,
   ⟨2187, 2203, 512, 44, 11, 1, false⟩, ⟨2203, 2219, 512, 44, 11, 1, false⟩,
   ⟨2219, 2235, 512, 44, 11, 1, false⟩, ⟨2235, 2251, 512, 44, 11, 1, false⟩,
   ⟨2251, 2267, 512, 44, 10, 1, false⟩, ⟨2267, 2299, 512, 44, 13, 1, false⟩,
   ⟨2299, 2327, 512, 44, 11, 1, false⟩]
private theorem m7a_18aba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_18aba_pPos m7a_18aba_pNeg m7a_18aba_pPosCol m7a_18aba_pNegCol
      2057 2060 4800 4805 4000 2 48 1 2327 512 1663 512 m7a_18aba_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od2_g0_52 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_18aba_od2_g0 :
    OnRect 2057 2060 4800 4805 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_18aba_alpha 48 1 2
        1663 512 2327 512) :=
  m7a_18aba_gOddSeg 2 1663 512 (by decide) 2327 512 (by decide)
    m7a_18aba_od2_g0_boxes rfl m7a_18aba_od2_g0_ok

private theorem m7a_18aba_od3_g0_0 :
    m7a_18aba_odBoxOk 3
      ⟨1085, 1093, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_1 :
    m7a_18aba_odBoxOk 3
      ⟨1093, 1101, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_2 :
    m7a_18aba_odBoxOk 3
      ⟨1101, 1109, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_3 :
    m7a_18aba_odBoxOk 3
      ⟨1109, 1117, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_4 :
    m7a_18aba_odBoxOk 3
      ⟨1117, 1125, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_5 :
    m7a_18aba_odBoxOk 3
      ⟨1125, 1133, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_6 :
    m7a_18aba_odBoxOk 3
      ⟨1133, 1137, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_7 :
    m7a_18aba_odBoxOk 3
      ⟨1137, 1141, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_8 :
    m7a_18aba_odBoxOk 3
      ⟨1141, 1145, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_9 :
    m7a_18aba_odBoxOk 3
      ⟨1145, 1149, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_10 :
    m7a_18aba_odBoxOk 3
      ⟨1149, 1153, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_11 :
    m7a_18aba_odBoxOk 3
      ⟨1153, 1155, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_12 :
    m7a_18aba_odBoxOk 3
      ⟨1155, 1157, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_13 :
    m7a_18aba_odBoxOk 3
      ⟨1157, 1159, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_14 :
    m7a_18aba_odBoxOk 3
      ⟨1159, 1161, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_15 :
    m7a_18aba_odBoxOk 3
      ⟨1161, 1163, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_16 :
    m7a_18aba_odBoxOk 3
      ⟨1163, 1165, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_17 :
    m7a_18aba_odBoxOk 3
      ⟨1165, 1167, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_18 :
    m7a_18aba_odBoxOk 3
      ⟨1167, 1169, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_19 :
    m7a_18aba_odBoxOk 3
      ⟨1169, 1171, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_20 :
    m7a_18aba_odBoxOk 3
      ⟨1171, 1173, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_21 :
    m7a_18aba_odBoxOk 3
      ⟨1173, 1175, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_22 :
    m7a_18aba_odBoxOk 3
      ⟨1175, 1177, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_23 :
    m7a_18aba_odBoxOk 3
      ⟨1177, 1179, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_24 :
    m7a_18aba_odBoxOk 3
      ⟨1179, 1181, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_25 :
    m7a_18aba_odBoxOk 3
      ⟨1181, 1183, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_26 :
    m7a_18aba_odBoxOk 3
      ⟨1183, 1187, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_27 :
    m7a_18aba_odBoxOk 3
      ⟨1187, 1191, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_28 :
    m7a_18aba_odBoxOk 3
      ⟨1191, 1195, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_29 :
    m7a_18aba_odBoxOk 3
      ⟨1195, 1199, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_30 :
    m7a_18aba_odBoxOk 3
      ⟨1199, 1203, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_31 :
    m7a_18aba_odBoxOk 3
      ⟨1203, 1207, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_32 :
    m7a_18aba_odBoxOk 3
      ⟨1207, 1211, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_33 :
    m7a_18aba_odBoxOk 3
      ⟨1211, 1215, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_34 :
    m7a_18aba_odBoxOk 3
      ⟨1215, 1223, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_35 :
    m7a_18aba_odBoxOk 3
      ⟨1223, 1231, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_36 :
    m7a_18aba_odBoxOk 3
      ⟨1231, 1239, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_37 :
    m7a_18aba_odBoxOk 3
      ⟨1239, 1247, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_38 :
    m7a_18aba_odBoxOk 3
      ⟨1247, 1255, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_39 :
    m7a_18aba_odBoxOk 3
      ⟨1255, 1263, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_40 :
    m7a_18aba_odBoxOk 3
      ⟨1263, 1271, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_41 :
    m7a_18aba_odBoxOk 3
      ⟨1271, 1278, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_g0_42 :
    m7a_18aba_odBoxOk 3
      ⟨1278, 1285, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m7a_18aba_od3_g0_boxes : List OddFastBox :=
  [⟨1085, 1093, 256, 44, 12, 1, true⟩, ⟨1093, 1101, 256, 44, 12, 1, true⟩,
   ⟨1101, 1109, 256, 44, 12, 1, true⟩, ⟨1109, 1117, 256, 44, 12, 1, true⟩,
   ⟨1117, 1125, 256, 44, 13, 1, true⟩, ⟨1125, 1133, 256, 44, 14, 1, true⟩,
   ⟨1133, 1137, 256, 44, 12, 1, true⟩, ⟨1137, 1141, 256, 44, 13, 1, true⟩,
   ⟨1141, 1145, 256, 44, 13, 1, true⟩, ⟨1145, 1149, 256, 44, 14, 1, true⟩,
   ⟨1149, 1153, 256, 44, 14, 1, true⟩, ⟨1153, 1155, 256, 44, 14, 1, false⟩,
   ⟨1155, 1157, 256, 44, 14, 1, false⟩, ⟨1157, 1159, 256, 44, 14, 1, false⟩,
   ⟨1159, 1161, 256, 44, 14, 1, false⟩, ⟨1161, 1163, 256, 44, 14, 1, false⟩,
   ⟨1163, 1165, 256, 44, 14, 1, false⟩, ⟨1165, 1167, 256, 44, 14, 1, false⟩,
   ⟨1167, 1169, 256, 44, 14, 1, false⟩, ⟨1169, 1171, 256, 44, 14, 1, false⟩,
   ⟨1171, 1173, 256, 44, 14, 1, false⟩, ⟨1173, 1175, 256, 44, 14, 1, false⟩,
   ⟨1175, 1177, 256, 44, 14, 1, false⟩, ⟨1177, 1179, 256, 44, 14, 1, false⟩,
   ⟨1179, 1181, 256, 44, 13, 1, false⟩, ⟨1181, 1183, 256, 44, 13, 1, false⟩,
   ⟨1183, 1187, 256, 44, 15, 1, false⟩, ⟨1187, 1191, 256, 44, 14, 1, false⟩,
   ⟨1191, 1195, 256, 44, 13, 1, false⟩, ⟨1195, 1199, 256, 44, 13, 1, false⟩,
   ⟨1199, 1203, 256, 44, 12, 1, false⟩, ⟨1203, 1207, 256, 44, 12, 1, false⟩,
   ⟨1207, 1211, 256, 44, 12, 1, false⟩, ⟨1211, 1215, 256, 44, 12, 1, false⟩,
   ⟨1215, 1223, 256, 44, 14, 1, false⟩, ⟨1223, 1231, 256, 44, 12, 1, false⟩,
   ⟨1231, 1239, 256, 44, 12, 1, false⟩, ⟨1239, 1247, 256, 44, 12, 1, false⟩,
   ⟨1247, 1255, 256, 44, 11, 1, false⟩, ⟨1255, 1263, 256, 44, 11, 1, false⟩,
   ⟨1263, 1271, 256, 44, 11, 1, false⟩, ⟨1271, 1278, 256, 44, 10, 1, false⟩,
   ⟨1278, 1285, 256, 44, 10, 1, false⟩]
private theorem m7a_18aba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_18aba_pPos m7a_18aba_pNeg m7a_18aba_pPosCol m7a_18aba_pNegCol
      2057 2060 4800 4805 4000 3 48 1 1285 256 1085 256 m7a_18aba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od3_g0_42 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_18aba_od3_g0 :
    OnRect 2057 2060 4800 4805 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_18aba_alpha 48 1 3
        1085 256 1285 256) :=
  m7a_18aba_gOddSeg 3 1085 256 (by decide) 1285 256 (by decide)
    m7a_18aba_od3_g0_boxes rfl m7a_18aba_od3_g0_ok

private theorem m7a_18aba_od5_g0_0 :
    m7a_18aba_odBoxOk 5
      ⟨1633, 1641, 256, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od5_g0_1 :
    m7a_18aba_odBoxOk 5
      ⟨1641, 1645, 256, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od5_g0_2 :
    m7a_18aba_odBoxOk 5
      ⟨1645, 1649, 256, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od5_g0_3 :
    m7a_18aba_odBoxOk 5
      ⟨1649, 1653, 256, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od5_g0_4 :
    m7a_18aba_odBoxOk 5
      ⟨1653, 1657, 256, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od5_g0_5 :
    m7a_18aba_odBoxOk 5
      ⟨1657, 1661, 256, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od5_g0_6 :
    m7a_18aba_odBoxOk 5
      ⟨1661, 1665, 256, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od5_g0_7 :
    m7a_18aba_odBoxOk 5
      ⟨1665, 1669, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od5_g0_8 :
    m7a_18aba_odBoxOk 5
      ⟨1669, 1673, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od5_g0_9 :
    m7a_18aba_odBoxOk 5
      ⟨1673, 1677, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od5_g0_10 :
    m7a_18aba_odBoxOk 5
      ⟨1677, 1681, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od5_g0_11 :
    m7a_18aba_odBoxOk 5
      ⟨1681, 1685, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od5_g0_12 :
    m7a_18aba_odBoxOk 5
      ⟨1685, 1693, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od5_g0_13 :
    m7a_18aba_odBoxOk 5
      ⟨1693, 1697, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m7a_18aba_od5_g0_boxes : List OddFastBox :=
  [⟨1633, 1641, 256, 42, 12, 1, true⟩, ⟨1641, 1645, 256, 42, 12, 1, true⟩,
   ⟨1645, 1649, 256, 42, 12, 1, true⟩, ⟨1649, 1653, 256, 42, 12, 1, true⟩,
   ⟨1653, 1657, 256, 42, 13, 1, true⟩, ⟨1657, 1661, 256, 42, 14, 1, true⟩,
   ⟨1661, 1665, 256, 42, 13, 1, true⟩, ⟨1665, 1669, 256, 42, 13, 1, false⟩,
   ⟨1669, 1673, 256, 42, 12, 1, false⟩, ⟨1673, 1677, 256, 42, 12, 1, false⟩,
   ⟨1677, 1681, 256, 42, 12, 1, false⟩, ⟨1681, 1685, 256, 42, 11, 1, false⟩,
   ⟨1685, 1693, 256, 42, 13, 1, false⟩, ⟨1693, 1697, 256, 42, 10, 1, false⟩]
private theorem m7a_18aba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_18aba_pPos m7a_18aba_pNeg m7a_18aba_pPosCol m7a_18aba_pNegCol
      2057 2060 4800 4805 4000 5 48 1 1697 256 1633 256 m7a_18aba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_18aba_od5_g0_13 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_18aba_od5_g0 :
    OnRect 2057 2060 4800 4805 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_18aba_alpha 48 1 5
        1633 256 1697 256) :=
  m7a_18aba_gOddSeg 5 1633 256 (by decide) 1697 256 (by decide)
    m7a_18aba_od5_g0_boxes rfl m7a_18aba_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
