/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A19abbCore

/-!
# Tile-level gap boxes for `m7a_19abb` (windows the parent `pcp063` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_19abb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_19abb_m11 m7a_19abb_m12 m7a_19abb_m22
      m7a_19abb_m11Col m7a_19abb_m12Col m7a_19abb_m22Col
      m7a_19abb_hsI m7a_19abb_hσI m7a_19abb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 4825 4830 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_19abb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_19abb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_19abb_m11 m7a_19abb_m12 m7a_19abb_m22
    m7a_19abb_m11Col m7a_19abb_m12Col m7a_19abb_m22Col
    (by decide) (by decide) (by decide) m7a_19abb_mat_ok
    m7a_19abb_m11Col_ok m7a_19abb_m12Col_ok m7a_19abb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_19abb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_19abb_pPos m7a_19abb_pNeg
      m7a_19abb_pPosCol m7a_19abb_pNegCol
      2057 2060 4825 4830 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 4825 4830 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_19abb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_19abb_δ0I.Mem s35_scale
      (((4825 + 4830 - (2057 + 2060) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_19abb_hδI.Mem s35_scale
      (((4830 - 4825 + (2060 - 2057) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_19abb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_19abb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_19abb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_19abb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_19abb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_19abb_psi_ok
    m7a_19abb_pPosCol_ok m7a_19abb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_19abb_ev4_g0_0 :
    m7a_19abb_evBoxOk 4
      ⟨640, 641, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_19abb_ev4_g0_1 :
    m7a_19abb_evBoxOk 4
      ⟨641, 642, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private def m7a_19abb_ev4_g0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 6, 1⟩, ⟨641, 642, 128, 22, 6, 1⟩]
private theorem m7a_19abb_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7a_19abb_m11 m7a_19abb_m12 m7a_19abb_m22
      m7a_19abb_m11Col m7a_19abb_m12Col m7a_19abb_m22Col
      m7a_19abb_hsI m7a_19abb_hσI m7a_19abb_heI
      4 48 1 642 128 640 128 m7a_19abb_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7a_19abb_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7a_19abb_ev4_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m7a_19abb_ev4_g0 :
    OnRect 2057 2060 4825 4830 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_19abb_alpha 48 1 4
        640 128 642 128) :=
  m7a_19abb_gEvenSeg 4 640 128 (by decide) 642 128 (by decide)
    m7a_19abb_ev4_g0_boxes rfl m7a_19abb_ev4_g0_ok

private theorem m7a_19abb_od2_g0_0 :
    m7a_19abb_odBoxOk 2
      ⟨1663, 1679, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_1 :
    m7a_19abb_odBoxOk 2
      ⟨1679, 1695, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_2 :
    m7a_19abb_odBoxOk 2
      ⟨1695, 1711, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_3 :
    m7a_19abb_odBoxOk 2
      ⟨1711, 1727, 512, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_4 :
    m7a_19abb_odBoxOk 2
      ⟨1727, 1735, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_5 :
    m7a_19abb_odBoxOk 2
      ⟨1735, 1743, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_6 :
    m7a_19abb_odBoxOk 2
      ⟨1743, 1751, 512, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_7 :
    m7a_19abb_odBoxOk 2
      ⟨1751, 1755, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_8 :
    m7a_19abb_odBoxOk 2
      ⟨1755, 1759, 512, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_9 :
    m7a_19abb_odBoxOk 2
      ⟨1759, 1763, 512, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_10 :
    m7a_19abb_odBoxOk 2
      ⟨1763, 1765, 512, 51, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_11 :
    m7a_19abb_odBoxOk 2
      ⟨1765, 1767, 512, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_12 :
    m7a_19abb_odBoxOk 2
      ⟨1767, 1769, 512, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_13 :
    m7a_19abb_odBoxOk 2
      ⟨1769, 1771, 512, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_14 :
    m7a_19abb_odBoxOk 2
      ⟨1771, 1773, 512, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_15 :
    m7a_19abb_odBoxOk 2
      ⟨1773, 1777, 512, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_16 :
    m7a_19abb_odBoxOk 2
      ⟨1777, 1781, 512, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_17 :
    m7a_19abb_odBoxOk 2
      ⟨1781, 1785, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_18 :
    m7a_19abb_odBoxOk 2
      ⟨1785, 1793, 512, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_19 :
    m7a_19abb_odBoxOk 2
      ⟨1793, 1797, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_20 :
    m7a_19abb_odBoxOk 2
      ⟨1797, 1801, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_21 :
    m7a_19abb_odBoxOk 2
      ⟨1801, 1805, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_22 :
    m7a_19abb_odBoxOk 2
      ⟨1805, 1813, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_23 :
    m7a_19abb_odBoxOk 2
      ⟨1813, 1821, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_24 :
    m7a_19abb_odBoxOk 2
      ⟨1821, 1829, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_25 :
    m7a_19abb_odBoxOk 2
      ⟨1829, 1837, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_26 :
    m7a_19abb_odBoxOk 2
      ⟨1837, 1845, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_27 :
    m7a_19abb_odBoxOk 2
      ⟨1845, 1853, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_28 :
    m7a_19abb_odBoxOk 2
      ⟨1853, 1861, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_29 :
    m7a_19abb_odBoxOk 2
      ⟨1861, 1869, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_30 :
    m7a_19abb_odBoxOk 2
      ⟨1869, 1885, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_31 :
    m7a_19abb_odBoxOk 2
      ⟨1885, 1901, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_32 :
    m7a_19abb_odBoxOk 2
      ⟨1901, 1917, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_33 :
    m7a_19abb_odBoxOk 2
      ⟨1917, 1933, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_34 :
    m7a_19abb_odBoxOk 2
      ⟨1933, 1949, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_35 :
    m7a_19abb_odBoxOk 2
      ⟨1949, 1965, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_36 :
    m7a_19abb_odBoxOk 2
      ⟨1965, 1981, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_37 :
    m7a_19abb_odBoxOk 2
      ⟨1981, 1997, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_38 :
    m7a_19abb_odBoxOk 2
      ⟨1997, 2013, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_39 :
    m7a_19abb_odBoxOk 2
      ⟨2013, 2029, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_40 :
    m7a_19abb_odBoxOk 2
      ⟨2029, 2045, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_41 :
    m7a_19abb_odBoxOk 2
      ⟨2045, 2061, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_42 :
    m7a_19abb_odBoxOk 2
      ⟨2061, 2077, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_43 :
    m7a_19abb_odBoxOk 2
      ⟨2077, 2093, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_44 :
    m7a_19abb_odBoxOk 2
      ⟨2093, 2109, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_45 :
    m7a_19abb_odBoxOk 2
      ⟨2109, 2125, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_46 :
    m7a_19abb_odBoxOk 2
      ⟨2125, 2141, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_47 :
    m7a_19abb_odBoxOk 2
      ⟨2141, 2157, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_48 :
    m7a_19abb_odBoxOk 2
      ⟨2157, 2173, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_49 :
    m7a_19abb_odBoxOk 2
      ⟨2173, 2189, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_50 :
    m7a_19abb_odBoxOk 2
      ⟨2189, 2205, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_51 :
    m7a_19abb_odBoxOk 2
      ⟨2205, 2221, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_52 :
    m7a_19abb_odBoxOk 2
      ⟨2221, 2237, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_53 :
    m7a_19abb_odBoxOk 2
      ⟨2237, 2253, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_54 :
    m7a_19abb_odBoxOk 2
      ⟨2253, 2269, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_55 :
    m7a_19abb_odBoxOk 2
      ⟨2269, 2285, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_56 :
    m7a_19abb_odBoxOk 2
      ⟨2285, 2317, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od2_g0_57 :
    m7a_19abb_odBoxOk 2
      ⟨2317, 2327, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m7a_19abb_od2_g0_boxes : List OddFastBox :=
  [⟨1663, 1679, 512, 45, 12, 1, true⟩, ⟨1679, 1695, 512, 45, 13, 1, true⟩,
   ⟨1695, 1711, 512, 45, 13, 1, true⟩, ⟨1711, 1727, 512, 45, 16, 1, true⟩,
   ⟨1727, 1735, 512, 45, 13, 1, true⟩, ⟨1735, 1743, 512, 45, 14, 1, true⟩,
   ⟨1743, 1751, 512, 45, 16, 1, true⟩, ⟨1751, 1755, 512, 45, 15, 1, true⟩,
   ⟨1755, 1759, 512, 45, 16, 1, true⟩, ⟨1759, 1763, 512, 45, 15, 4, true⟩,
   ⟨1763, 1765, 512, 51, 15, 4, true⟩, ⟨1765, 1767, 512, 51, 16, 4, true⟩,
   ⟨1767, 1769, 512, 51, 16, 4, true⟩, ⟨1769, 1771, 512, 51, 16, 4, true⟩,
   ⟨1771, 1773, 512, 51, 16, 4, true⟩, ⟨1773, 1777, 512, 45, 17, 4, true⟩,
   ⟨1777, 1781, 512, 45, 15, 4, true⟩, ⟨1781, 1785, 512, 45, 15, 1, true⟩,
   ⟨1785, 1793, 512, 45, 15, 4, true⟩, ⟨1793, 1797, 512, 45, 14, 1, false⟩,
   ⟨1797, 1801, 512, 45, 13, 1, false⟩, ⟨1801, 1805, 512, 45, 13, 1, false⟩,
   ⟨1805, 1813, 512, 45, 15, 1, false⟩, ⟨1813, 1821, 512, 45, 14, 1, false⟩,
   ⟨1821, 1829, 512, 45, 13, 1, false⟩, ⟨1829, 1837, 512, 45, 13, 1, false⟩,
   ⟨1837, 1845, 512, 45, 12, 1, false⟩, ⟨1845, 1853, 512, 45, 12, 1, false⟩,
   ⟨1853, 1861, 512, 45, 12, 1, false⟩, ⟨1861, 1869, 512, 45, 12, 1, false⟩,
   ⟨1869, 1885, 512, 45, 14, 1, false⟩, ⟨1885, 1901, 512, 45, 13, 1, false⟩,
   ⟨1901, 1917, 512, 45, 12, 1, false⟩, ⟨1917, 1933, 512, 45, 12, 1, false⟩,
   ⟨1933, 1949, 512, 45, 12, 1, false⟩, ⟨1949, 1965, 512, 45, 11, 1, false⟩,
   ⟨1965, 1981, 512, 45, 11, 1, false⟩, ⟨1981, 1997, 512, 45, 11, 1, false⟩,
   ⟨1997, 2013, 512, 45, 11, 1, false⟩, ⟨2013, 2029, 512, 45, 11, 1, false⟩,
   ⟨2029, 2045, 512, 45, 11, 1, false⟩, ⟨2045, 2061, 512, 45, 11, 1, false⟩,
   ⟨2061, 2077, 512, 44, 11, 1, false⟩, ⟨2077, 2093, 512, 44, 11, 1, false⟩,
   ⟨2093, 2109, 512, 44, 11, 1, false⟩, ⟨2109, 2125, 512, 44, 11, 1, false⟩,
   ⟨2125, 2141, 512, 44, 11, 1, false⟩, ⟨2141, 2157, 512, 44, 11, 1, false⟩,
   ⟨2157, 2173, 512, 44, 11, 1, false⟩, ⟨2173, 2189, 512, 44, 11, 1, false⟩,
   ⟨2189, 2205, 512, 44, 11, 1, false⟩, ⟨2205, 2221, 512, 44, 11, 1, false⟩,
   ⟨2221, 2237, 512, 44, 11, 1, false⟩, ⟨2237, 2253, 512, 44, 11, 1, false⟩,
   ⟨2253, 2269, 512, 44, 11, 1, false⟩, ⟨2269, 2285, 512, 44, 11, 1, false⟩,
   ⟨2285, 2317, 512, 44, 13, 1, false⟩, ⟨2317, 2327, 512, 44, 10, 1, false⟩]
private theorem m7a_19abb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_19abb_pPos m7a_19abb_pNeg m7a_19abb_pPosCol m7a_19abb_pNegCol
      2057 2060 4825 4830 4000 2 48 1 2327 512 1663 512 m7a_19abb_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od2_g0_57 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_19abb_od2_g0 :
    OnRect 2057 2060 4825 4830 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_19abb_alpha 48 1 2
        1663 512 2327 512) :=
  m7a_19abb_gOddSeg 2 1663 512 (by decide) 2327 512 (by decide)
    m7a_19abb_od2_g0_boxes rfl m7a_19abb_od2_g0_ok

private theorem m7a_19abb_od3_g0_0 :
    m7a_19abb_odBoxOk 3
      ⟨1085, 1093, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_1 :
    m7a_19abb_odBoxOk 3
      ⟨1093, 1101, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_2 :
    m7a_19abb_odBoxOk 3
      ⟨1101, 1109, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_3 :
    m7a_19abb_odBoxOk 3
      ⟨1109, 1117, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_4 :
    m7a_19abb_odBoxOk 3
      ⟨1117, 1125, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_5 :
    m7a_19abb_odBoxOk 3
      ⟨1125, 1133, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_6 :
    m7a_19abb_odBoxOk 3
      ⟨1133, 1137, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_7 :
    m7a_19abb_odBoxOk 3
      ⟨1137, 1141, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_8 :
    m7a_19abb_odBoxOk 3
      ⟨1141, 1145, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_9 :
    m7a_19abb_odBoxOk 3
      ⟨1145, 1149, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_10 :
    m7a_19abb_odBoxOk 3
      ⟨1149, 1153, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_11 :
    m7a_19abb_odBoxOk 3
      ⟨1153, 1155, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_12 :
    m7a_19abb_odBoxOk 3
      ⟨1155, 1157, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_13 :
    m7a_19abb_odBoxOk 3
      ⟨1157, 1159, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_14 :
    m7a_19abb_odBoxOk 3
      ⟨1159, 1161, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_15 :
    m7a_19abb_odBoxOk 3
      ⟨1161, 1163, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_16 :
    m7a_19abb_odBoxOk 3
      ⟨1163, 1165, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_17 :
    m7a_19abb_odBoxOk 3
      ⟨1165, 1167, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_18 :
    m7a_19abb_odBoxOk 3
      ⟨1167, 1169, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_19 :
    m7a_19abb_odBoxOk 3
      ⟨1169, 1171, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_20 :
    m7a_19abb_odBoxOk 3
      ⟨1171, 1173, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_21 :
    m7a_19abb_odBoxOk 3
      ⟨1173, 1177, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_22 :
    m7a_19abb_odBoxOk 3
      ⟨1177, 1181, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_23 :
    m7a_19abb_odBoxOk 3
      ⟨1181, 1185, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_24 :
    m7a_19abb_odBoxOk 3
      ⟨1185, 1189, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_25 :
    m7a_19abb_odBoxOk 3
      ⟨1189, 1193, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_26 :
    m7a_19abb_odBoxOk 3
      ⟨1193, 1197, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_27 :
    m7a_19abb_odBoxOk 3
      ⟨1197, 1201, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_28 :
    m7a_19abb_odBoxOk 3
      ⟨1201, 1205, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_29 :
    m7a_19abb_odBoxOk 3
      ⟨1205, 1209, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_30 :
    m7a_19abb_odBoxOk 3
      ⟨1209, 1213, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_31 :
    m7a_19abb_odBoxOk 3
      ⟨1213, 1221, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_32 :
    m7a_19abb_odBoxOk 3
      ⟨1221, 1229, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_33 :
    m7a_19abb_odBoxOk 3
      ⟨1229, 1237, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_34 :
    m7a_19abb_odBoxOk 3
      ⟨1237, 1245, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_35 :
    m7a_19abb_odBoxOk 3
      ⟨1245, 1253, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_36 :
    m7a_19abb_odBoxOk 3
      ⟨1253, 1261, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_37 :
    m7a_19abb_odBoxOk 3
      ⟨1261, 1269, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_38 :
    m7a_19abb_odBoxOk 3
      ⟨1269, 1277, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_g0_39 :
    m7a_19abb_odBoxOk 3
      ⟨1277, 1285, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m7a_19abb_od3_g0_boxes : List OddFastBox :=
  [⟨1085, 1093, 256, 44, 12, 1, true⟩, ⟨1093, 1101, 256, 44, 12, 1, true⟩,
   ⟨1101, 1109, 256, 44, 12, 1, true⟩, ⟨1109, 1117, 256, 44, 12, 1, true⟩,
   ⟨1117, 1125, 256, 44, 13, 1, true⟩, ⟨1125, 1133, 256, 44, 14, 1, true⟩,
   ⟨1133, 1137, 256, 44, 12, 1, true⟩, ⟨1137, 1141, 256, 44, 13, 1, true⟩,
   ⟨1141, 1145, 256, 44, 13, 1, true⟩, ⟨1145, 1149, 256, 44, 13, 1, true⟩,
   ⟨1149, 1153, 256, 44, 14, 1, true⟩, ⟨1153, 1155, 256, 44, 13, 1, false⟩,
   ⟨1155, 1157, 256, 44, 13, 1, false⟩, ⟨1157, 1159, 256, 44, 13, 1, false⟩,
   ⟨1159, 1161, 256, 44, 13, 1, false⟩, ⟨1161, 1163, 256, 44, 13, 1, false⟩,
   ⟨1163, 1165, 256, 44, 13, 1, false⟩, ⟨1165, 1167, 256, 44, 13, 1, false⟩,
   ⟨1167, 1169, 256, 44, 13, 1, false⟩, ⟨1169, 1171, 256, 44, 13, 1, false⟩,
   ⟨1171, 1173, 256, 44, 13, 1, false⟩, ⟨1173, 1177, 256, 44, 16, 1, false⟩,
   ⟨1177, 1181, 256, 44, 14, 1, false⟩, ⟨1181, 1185, 256, 44, 14, 1, false⟩,
   ⟨1185, 1189, 256, 44, 13, 1, false⟩, ⟨1189, 1193, 256, 44, 13, 1, false⟩,
   ⟨1193, 1197, 256, 44, 12, 1, false⟩, ⟨1197, 1201, 256, 44, 12, 1, false⟩,
   ⟨1201, 1205, 256, 44, 12, 1, false⟩, ⟨1205, 1209, 256, 44, 12, 1, false⟩,
   ⟨1209, 1213, 256, 44, 12, 1, false⟩, ⟨1213, 1221, 256, 44, 14, 1, false⟩,
   ⟨1221, 1229, 256, 44, 12, 1, false⟩, ⟨1229, 1237, 256, 44, 12, 1, false⟩,
   ⟨1237, 1245, 256, 44, 12, 1, false⟩, ⟨1245, 1253, 256, 44, 11, 1, false⟩,
   ⟨1253, 1261, 256, 44, 11, 1, false⟩, ⟨1261, 1269, 256, 44, 11, 1, false⟩,
   ⟨1269, 1277, 256, 44, 11, 1, false⟩, ⟨1277, 1285, 256, 44, 10, 1, false⟩]
private theorem m7a_19abb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_19abb_pPos m7a_19abb_pNeg m7a_19abb_pPosCol m7a_19abb_pNegCol
      2057 2060 4825 4830 4000 3 48 1 1285 256 1085 256 m7a_19abb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od3_g0_39 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_19abb_od3_g0 :
    OnRect 2057 2060 4825 4830 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_19abb_alpha 48 1 3
        1085 256 1285 256) :=
  m7a_19abb_gOddSeg 3 1085 256 (by decide) 1285 256 (by decide)
    m7a_19abb_od3_g0_boxes rfl m7a_19abb_od3_g0_ok

private theorem m7a_19abb_od5_g0_0 :
    m7a_19abb_odBoxOk 5
      ⟨1633, 1641, 256, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od5_g0_1 :
    m7a_19abb_odBoxOk 5
      ⟨1641, 1649, 256, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od5_g0_2 :
    m7a_19abb_odBoxOk 5
      ⟨1649, 1657, 256, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od5_g0_3 :
    m7a_19abb_odBoxOk 5
      ⟨1657, 1665, 256, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od5_g0_4 :
    m7a_19abb_odBoxOk 5
      ⟨1665, 1669, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od5_g0_5 :
    m7a_19abb_odBoxOk 5
      ⟨1669, 1673, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od5_g0_6 :
    m7a_19abb_odBoxOk 5
      ⟨1673, 1681, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od5_g0_7 :
    m7a_19abb_odBoxOk 5
      ⟨1681, 1689, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od5_g0_8 :
    m7a_19abb_odBoxOk 5
      ⟨1689, 1697, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_19abb_od5_g0_boxes : List OddFastBox :=
  [⟨1633, 1641, 256, 42, 12, 1, true⟩, ⟨1641, 1649, 256, 42, 12, 1, true⟩,
   ⟨1649, 1657, 256, 42, 13, 1, true⟩, ⟨1657, 1665, 256, 42, 13, 1, true⟩,
   ⟨1665, 1669, 256, 42, 11, 1, false⟩, ⟨1669, 1673, 256, 42, 11, 1, false⟩,
   ⟨1673, 1681, 256, 42, 13, 1, false⟩, ⟨1681, 1689, 256, 42, 12, 1, false⟩,
   ⟨1689, 1697, 256, 42, 11, 1, false⟩]
private theorem m7a_19abb_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_19abb_pPos m7a_19abb_pNeg m7a_19abb_pPosCol m7a_19abb_pNegCol
      2057 2060 4825 4830 4000 5 48 1 1697 256 1633 256 m7a_19abb_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19abb_od5_g0_8 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_19abb_od5_g0 :
    OnRect 2057 2060 4825 4830 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_19abb_alpha 48 1 5
        1633 256 1697 256) :=
  m7a_19abb_gOddSeg 5 1633 256 (by decide) 1697 256 (by decide)
    m7a_19abb_od5_g0_boxes rfl m7a_19abb_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
