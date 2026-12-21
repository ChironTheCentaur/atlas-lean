/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B33aCore

/-!
# Tile-level gap boxes for `m5b_33a` (windows the parent `pcp079` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m5b_33a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m5b_33a_m11 m5b_33a_m12 m5b_33a_m22
      m5b_33a_m11Col m5b_33a_m12Col m5b_33a_m22Col
      m5b_33a_hsI m5b_33a_hσI m5b_33a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1021 1024 2630 2635 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_33a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_33a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m5b_33a_m11 m5b_33a_m12 m5b_33a_m22
    m5b_33a_m11Col m5b_33a_m12Col m5b_33a_m22Col
    (by decide) (by decide) (by decide) m5b_33a_mat_ok
    m5b_33a_m11Col_ok m5b_33a_m12Col_ok m5b_33a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m5b_33a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m5b_33a_pPos m5b_33a_pNeg
      m5b_33a_pPosCol m5b_33a_pNegCol
      1021 1024 2630 2635 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1021 1024 2630 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_33a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m5b_33a_δ0I.Mem s35_scale
      (((2630 + 2635 - (1021 + 1024) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m5b_33a_hδI.Mem s35_scale
      (((2635 - 2630 + (1024 - 1021) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_33a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_33a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m5b_33a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m5b_33a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_33a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m5b_33a_psi_ok
    m5b_33a_pPosCol_ok m5b_33a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m5b_33a_ev6_g0_0 :
    m5b_33a_evBoxOk 6
      ⟨1792, 1793, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33a_ev6_g0_1 :
    m5b_33a_evBoxOk 6
      ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33a_ev6_g0_2 :
    m5b_33a_evBoxOk 6
      ⟨1795, 1796, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private def m5b_33a_ev6_g0_boxes : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 6, 1⟩, ⟨1793, 1795, 256, 21, 6, 1⟩, ⟨1795, 1796, 256, 25, 5, 1⟩]
private theorem m5b_33a_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m5b_33a_m11 m5b_33a_m12 m5b_33a_m22
      m5b_33a_m11Col m5b_33a_m12Col m5b_33a_m22Col
      m5b_33a_hsI m5b_33a_hσI m5b_33a_heI
      6 48 1 1796 256 1792 256 m5b_33a_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m5b_33a_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_33a_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_33a_ev6_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m5b_33a_ev6_g0 :
    OnRect 1021 1024 2630 2635 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_33a_alpha 48 1 6
        1792 256 1796 256) :=
  m5b_33a_gEvenSeg 6 1792 256 (by decide) 1796 256 (by decide)
    m5b_33a_ev6_g0_boxes rfl m5b_33a_ev6_g0_ok

private theorem m5b_33a_od2_g0_0 :
    m5b_33a_odBoxOk 2
      ⟨1699, 1731, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_1 :
    m5b_33a_odBoxOk 2
      ⟨1731, 1747, 512, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_2 :
    m5b_33a_odBoxOk 2
      ⟨1747, 1763, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_3 :
    m5b_33a_odBoxOk 2
      ⟨1763, 1779, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_4 :
    m5b_33a_odBoxOk 2
      ⟨1779, 1795, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_5 :
    m5b_33a_odBoxOk 2
      ⟨1795, 1811, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_6 :
    m5b_33a_odBoxOk 2
      ⟨1811, 1827, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_7 :
    m5b_33a_odBoxOk 2
      ⟨1827, 1843, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_8 :
    m5b_33a_odBoxOk 2
      ⟨1843, 1859, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_9 :
    m5b_33a_odBoxOk 2
      ⟨1859, 1875, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_10 :
    m5b_33a_odBoxOk 2
      ⟨1875, 1891, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_11 :
    m5b_33a_odBoxOk 2
      ⟨1891, 1907, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_12 :
    m5b_33a_odBoxOk 2
      ⟨1907, 1923, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_13 :
    m5b_33a_odBoxOk 2
      ⟨1923, 1939, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_14 :
    m5b_33a_odBoxOk 2
      ⟨1939, 1955, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_15 :
    m5b_33a_odBoxOk 2
      ⟨1955, 1971, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_16 :
    m5b_33a_odBoxOk 2
      ⟨1971, 1987, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_17 :
    m5b_33a_odBoxOk 2
      ⟨1987, 2003, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_18 :
    m5b_33a_odBoxOk 2
      ⟨2003, 2019, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_19 :
    m5b_33a_odBoxOk 2
      ⟨2019, 2035, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_20 :
    m5b_33a_odBoxOk 2
      ⟨2035, 2051, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_21 :
    m5b_33a_odBoxOk 2
      ⟨2051, 2067, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_22 :
    m5b_33a_odBoxOk 2
      ⟨2067, 2083, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_23 :
    m5b_33a_odBoxOk 2
      ⟨2083, 2099, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_24 :
    m5b_33a_odBoxOk 2
      ⟨2099, 2115, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_25 :
    m5b_33a_odBoxOk 2
      ⟨2115, 2131, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_26 :
    m5b_33a_odBoxOk 2
      ⟨2131, 2147, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_27 :
    m5b_33a_odBoxOk 2
      ⟨2147, 2155, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_28 :
    m5b_33a_odBoxOk 2
      ⟨2155, 2163, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_29 :
    m5b_33a_odBoxOk 2
      ⟨2163, 2171, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_30 :
    m5b_33a_odBoxOk 2
      ⟨2171, 2179, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_31 :
    m5b_33a_odBoxOk 2
      ⟨2179, 2187, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_32 :
    m5b_33a_odBoxOk 2
      ⟨2187, 2195, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_33 :
    m5b_33a_odBoxOk 2
      ⟨2195, 2203, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_34 :
    m5b_33a_odBoxOk 2
      ⟨2203, 2211, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_35 :
    m5b_33a_odBoxOk 2
      ⟨2211, 2219, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_36 :
    m5b_33a_odBoxOk 2
      ⟨2219, 2227, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_37 :
    m5b_33a_odBoxOk 2
      ⟨2227, 2235, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_38 :
    m5b_33a_odBoxOk 2
      ⟨2235, 2243, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_39 :
    m5b_33a_odBoxOk 2
      ⟨2243, 2251, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_40 :
    m5b_33a_odBoxOk 2
      ⟨2251, 2259, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_41 :
    m5b_33a_odBoxOk 2
      ⟨2259, 2267, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_42 :
    m5b_33a_odBoxOk 2
      ⟨2267, 2275, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_43 :
    m5b_33a_odBoxOk 2
      ⟨2275, 2283, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_44 :
    m5b_33a_odBoxOk 2
      ⟨2283, 2291, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_45 :
    m5b_33a_odBoxOk 2
      ⟨2291, 2299, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_46 :
    m5b_33a_odBoxOk 2
      ⟨2299, 2307, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_47 :
    m5b_33a_odBoxOk 2
      ⟨2307, 2315, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_48 :
    m5b_33a_odBoxOk 2
      ⟨2315, 2323, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_49 :
    m5b_33a_odBoxOk 2
      ⟨2323, 2339, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_50 :
    m5b_33a_odBoxOk 2
      ⟨2339, 2355, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_51 :
    m5b_33a_odBoxOk 2
      ⟨2355, 2371, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_52 :
    m5b_33a_odBoxOk 2
      ⟨2371, 2387, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_53 :
    m5b_33a_odBoxOk 2
      ⟨2387, 2403, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_54 :
    m5b_33a_odBoxOk 2
      ⟨2403, 2419, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_55 :
    m5b_33a_odBoxOk 2
      ⟨2419, 2435, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_56 :
    m5b_33a_odBoxOk 2
      ⟨2435, 2451, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_57 :
    m5b_33a_odBoxOk 2
      ⟨2451, 2467, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_58 :
    m5b_33a_odBoxOk 2
      ⟨2467, 2499, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od2_g0_59 :
    m5b_33a_odBoxOk 2
      ⟨2499, 2507, 512, 44, 9, 1, false⟩ = true := by
  decide +kernel
private def m5b_33a_od2_g0_boxes : List OddFastBox :=
  [⟨1699, 1731, 512, 45, 12, 1, true⟩, ⟨1731, 1747, 512, 45, 11, 1, true⟩,
   ⟨1747, 1763, 512, 45, 12, 1, true⟩, ⟨1763, 1779, 512, 45, 12, 1, true⟩,
   ⟨1779, 1795, 512, 45, 12, 1, true⟩, ⟨1795, 1811, 512, 45, 15, 1, false⟩,
   ⟨1811, 1827, 512, 45, 15, 1, false⟩, ⟨1827, 1843, 512, 45, 14, 1, false⟩,
   ⟨1843, 1859, 512, 45, 14, 1, false⟩, ⟨1859, 1875, 512, 45, 13, 1, false⟩,
   ⟨1875, 1891, 512, 45, 13, 1, false⟩, ⟨1891, 1907, 512, 45, 13, 1, false⟩,
   ⟨1907, 1923, 512, 45, 13, 1, false⟩, ⟨1923, 1939, 512, 45, 12, 1, false⟩,
   ⟨1939, 1955, 512, 45, 12, 1, false⟩, ⟨1955, 1971, 512, 45, 12, 1, false⟩,
   ⟨1971, 1987, 512, 45, 12, 1, false⟩, ⟨1987, 2003, 512, 45, 12, 1, false⟩,
   ⟨2003, 2019, 512, 45, 12, 1, false⟩, ⟨2019, 2035, 512, 45, 12, 1, false⟩,
   ⟨2035, 2051, 512, 45, 12, 1, false⟩, ⟨2051, 2067, 512, 44, 12, 1, false⟩,
   ⟨2067, 2083, 512, 44, 12, 1, false⟩, ⟨2083, 2099, 512, 44, 13, 1, false⟩,
   ⟨2099, 2115, 512, 44, 13, 1, false⟩, ⟨2115, 2131, 512, 44, 14, 1, false⟩,
   ⟨2131, 2147, 512, 44, 15, 1, false⟩, ⟨2147, 2155, 512, 44, 12, 1, false⟩,
   ⟨2155, 2163, 512, 44, 12, 1, false⟩, ⟨2163, 2171, 512, 44, 12, 1, false⟩,
   ⟨2171, 2179, 512, 44, 13, 1, false⟩, ⟨2179, 2187, 512, 44, 13, 1, false⟩,
   ⟨2187, 2195, 512, 44, 13, 1, false⟩, ⟨2195, 2203, 512, 44, 13, 1, false⟩,
   ⟨2203, 2211, 512, 44, 14, 1, false⟩, ⟨2211, 2219, 512, 44, 14, 1, false⟩,
   ⟨2219, 2227, 512, 44, 14, 1, false⟩, ⟨2227, 2235, 512, 44, 14, 1, false⟩,
   ⟨2235, 2243, 512, 44, 15, 1, false⟩, ⟨2243, 2251, 512, 44, 15, 1, false⟩,
   ⟨2251, 2259, 512, 44, 15, 1, false⟩, ⟨2259, 2267, 512, 44, 14, 1, false⟩,
   ⟨2267, 2275, 512, 44, 14, 1, false⟩, ⟨2275, 2283, 512, 44, 14, 1, false⟩,
   ⟨2283, 2291, 512, 44, 13, 1, false⟩, ⟨2291, 2299, 512, 44, 13, 1, false⟩,
   ⟨2299, 2307, 512, 44, 13, 1, false⟩, ⟨2307, 2315, 512, 44, 12, 1, false⟩,
   ⟨2315, 2323, 512, 44, 12, 1, false⟩, ⟨2323, 2339, 512, 44, 14, 1, false⟩,
   ⟨2339, 2355, 512, 44, 13, 1, false⟩, ⟨2355, 2371, 512, 44, 12, 1, false⟩,
   ⟨2371, 2387, 512, 44, 12, 1, false⟩, ⟨2387, 2403, 512, 44, 11, 1, false⟩,
   ⟨2403, 2419, 512, 44, 11, 1, false⟩, ⟨2419, 2435, 512, 44, 11, 1, false⟩,
   ⟨2435, 2451, 512, 44, 10, 1, false⟩, ⟨2451, 2467, 512, 44, 10, 1, false⟩,
   ⟨2467, 2499, 512, 44, 12, 1, false⟩, ⟨2499, 2507, 512, 44, 9, 1, false⟩]
private theorem m5b_33a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_33a_pPos m5b_33a_pNeg m5b_33a_pPosCol m5b_33a_pNegCol
      1021 1024 2630 2635 2000 2 48 1 2507 512 1699 512 m5b_33a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od2_g0_59 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_33a_od2_g0 :
    OnRect 1021 1024 2630 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_33a_alpha 48 1 2
        1699 512 2507 512) :=
  m5b_33a_gOddSeg 2 1699 512 (by decide) 2507 512 (by decide)
    m5b_33a_od2_g0_boxes rfl m5b_33a_od2_g0_ok

private theorem m5b_33a_od3_g0_0 :
    m5b_33a_odBoxOk 3
      ⟨2143, 2175, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_1 :
    m5b_33a_odBoxOk 3
      ⟨2175, 2191, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_2 :
    m5b_33a_odBoxOk 3
      ⟨2191, 2207, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_3 :
    m5b_33a_odBoxOk 3
      ⟨2207, 2223, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_4 :
    m5b_33a_odBoxOk 3
      ⟨2223, 2239, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_5 :
    m5b_33a_odBoxOk 3
      ⟨2239, 2255, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_6 :
    m5b_33a_odBoxOk 3
      ⟨2255, 2271, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_7 :
    m5b_33a_odBoxOk 3
      ⟨2271, 2287, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_8 :
    m5b_33a_odBoxOk 3
      ⟨2287, 2303, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_9 :
    m5b_33a_odBoxOk 3
      ⟨2303, 2319, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_10 :
    m5b_33a_odBoxOk 3
      ⟨2319, 2327, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_11 :
    m5b_33a_odBoxOk 3
      ⟨2327, 2335, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_12 :
    m5b_33a_odBoxOk 3
      ⟨2335, 2343, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_13 :
    m5b_33a_odBoxOk 3
      ⟨2343, 2351, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_14 :
    m5b_33a_odBoxOk 3
      ⟨2351, 2359, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_15 :
    m5b_33a_odBoxOk 3
      ⟨2359, 2367, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_16 :
    m5b_33a_odBoxOk 3
      ⟨2367, 2375, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_17 :
    m5b_33a_odBoxOk 3
      ⟨2375, 2383, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_18 :
    m5b_33a_odBoxOk 3
      ⟨2383, 2391, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_19 :
    m5b_33a_odBoxOk 3
      ⟨2391, 2399, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_20 :
    m5b_33a_odBoxOk 3
      ⟨2399, 2407, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_21 :
    m5b_33a_odBoxOk 3
      ⟨2407, 2423, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_22 :
    m5b_33a_odBoxOk 3
      ⟨2423, 2439, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_23 :
    m5b_33a_odBoxOk 3
      ⟨2439, 2455, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_24 :
    m5b_33a_odBoxOk 3
      ⟨2455, 2471, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_25 :
    m5b_33a_odBoxOk 3
      ⟨2471, 2487, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_26 :
    m5b_33a_odBoxOk 3
      ⟨2487, 2503, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_27 :
    m5b_33a_odBoxOk 3
      ⟨2503, 2519, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od3_g0_28 :
    m5b_33a_odBoxOk 3
      ⟨2519, 2543, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m5b_33a_od3_g0_boxes : List OddFastBox :=
  [⟨2143, 2175, 512, 44, 14, 1, true⟩, ⟨2175, 2191, 512, 44, 11, 1, true⟩,
   ⟨2191, 2207, 512, 44, 11, 1, true⟩, ⟨2207, 2223, 512, 44, 11, 1, true⟩,
   ⟨2223, 2239, 512, 44, 11, 1, true⟩, ⟨2239, 2255, 512, 44, 12, 1, true⟩,
   ⟨2255, 2271, 512, 44, 12, 1, true⟩, ⟨2271, 2287, 512, 44, 12, 1, true⟩,
   ⟨2287, 2303, 512, 44, 12, 1, true⟩, ⟨2303, 2319, 512, 44, 13, 1, true⟩,
   ⟨2319, 2327, 512, 44, 12, 1, false⟩, ⟨2327, 2335, 512, 44, 12, 1, false⟩,
   ⟨2335, 2343, 512, 44, 12, 1, false⟩, ⟨2343, 2351, 512, 44, 12, 1, false⟩,
   ⟨2351, 2359, 512, 44, 12, 1, false⟩, ⟨2359, 2367, 512, 44, 12, 1, false⟩,
   ⟨2367, 2375, 512, 44, 12, 1, false⟩, ⟨2375, 2383, 512, 44, 12, 1, false⟩,
   ⟨2383, 2391, 512, 44, 12, 1, false⟩, ⟨2391, 2399, 512, 44, 12, 1, false⟩,
   ⟨2399, 2407, 512, 44, 11, 1, false⟩, ⟨2407, 2423, 512, 44, 14, 1, false⟩,
   ⟨2423, 2439, 512, 44, 13, 1, false⟩, ⟨2439, 2455, 512, 44, 12, 1, false⟩,
   ⟨2455, 2471, 512, 44, 11, 1, false⟩, ⟨2471, 2487, 512, 44, 11, 1, false⟩,
   ⟨2487, 2503, 512, 44, 11, 1, false⟩, ⟨2503, 2519, 512, 44, 11, 1, false⟩,
   ⟨2519, 2543, 512, 44, 11, 1, false⟩]
private theorem m5b_33a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_33a_pPos m5b_33a_pNeg m5b_33a_pPosCol m5b_33a_pNegCol
      1021 1024 2630 2635 2000 3 48 1 2543 512 2143 512 m5b_33a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od3_g0_28 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_33a_od3_g0 :
    OnRect 1021 1024 2630 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_33a_alpha 48 1 3
        2143 512 2543 512) :=
  m5b_33a_gOddSeg 3 2143 512 (by decide) 2543 512 (by decide)
    m5b_33a_od3_g0_boxes rfl m5b_33a_od3_g0_ok

private theorem m5b_33a_od4_g0_0 :
    m5b_33a_odBoxOk 4
      ⟨3037, 3054, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od4_g0_1 :
    m5b_33a_odBoxOk 4
      ⟨3054, 3071, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od4_g0_2 :
    m5b_33a_odBoxOk 4
      ⟨6142, 6159, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od4_g0_3 :
    m5b_33a_odBoxOk 4
      ⟨6159, 6176, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od4_g0_4 :
    m5b_33a_odBoxOk 4
      ⟨6176, 6193, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od4_g0_5 :
    m5b_33a_odBoxOk 4
      ⟨6193, 6210, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od4_g0_6 :
    m5b_33a_odBoxOk 4
      ⟨6210, 6227, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od4_g0_7 :
    m5b_33a_odBoxOk 4
      ⟨6227, 6244, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od4_g0_8 :
    m5b_33a_odBoxOk 4
      ⟨6244, 6261, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od4_g0_9 :
    m5b_33a_odBoxOk 4
      ⟨6261, 6278, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od4_g0_10 :
    m5b_33a_odBoxOk 4
      ⟨3139, 3156, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od4_g0_11 :
    m5b_33a_odBoxOk 4
      ⟨3156, 3173, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m5b_33a_od4_g0_boxes : List OddFastBox :=
  [⟨3037, 3054, 512, 43, 11, 1, false⟩, ⟨3054, 3071, 512, 43, 13, 1, false⟩,
   ⟨6142, 6159, 1024, 43, 12, 1, false⟩, ⟨6159, 6176, 1024, 42, 12, 1, false⟩,
   ⟨6176, 6193, 1024, 42, 13, 1, false⟩, ⟨6193, 6210, 1024, 42, 14, 1, false⟩,
   ⟨6210, 6227, 1024, 42, 14, 1, false⟩, ⟨6227, 6244, 1024, 42, 13, 1, false⟩,
   ⟨6244, 6261, 1024, 42, 12, 1, false⟩, ⟨6261, 6278, 1024, 42, 11, 1, false⟩,
   ⟨3139, 3156, 512, 42, 13, 1, false⟩, ⟨3156, 3173, 512, 42, 11, 1, false⟩]
private theorem m5b_33a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_33a_pPos m5b_33a_pNeg m5b_33a_pPosCol m5b_33a_pNegCol
      1021 1024 2630 2635 2000 4 48 1 3173 512 3037 512 m5b_33a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od4_g0_11 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_33a_od4_g0 :
    OnRect 1021 1024 2630 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_33a_alpha 48 1 4
        3037 512 3173 512) :=
  m5b_33a_gOddSeg 4 3037 512 (by decide) 3173 512 (by decide)
    m5b_33a_od4_g0_boxes rfl m5b_33a_od4_g0_ok

private theorem m5b_33a_od5_g0_0 :
    m5b_33a_odBoxOk 5
      ⟨7015, 7039, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od5_g0_1 :
    m5b_33a_odBoxOk 5
      ⟨7039, 7063, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od5_g0_2 :
    m5b_33a_odBoxOk 5
      ⟨7063, 7087, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od5_g0_3 :
    m5b_33a_odBoxOk 5
      ⟨7087, 7111, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od5_g0_4 :
    m5b_33a_odBoxOk 5
      ⟨7111, 7135, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od5_g0_5 :
    m5b_33a_odBoxOk 5
      ⟨7135, 7159, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od5_g0_6 :
    m5b_33a_odBoxOk 5
      ⟨7159, 7183, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od5_g0_7 :
    m5b_33a_odBoxOk 5
      ⟨7183, 7207, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od5_g0_8 :
    m5b_33a_odBoxOk 5
      ⟨7207, 7231, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od5_g0_9 :
    m5b_33a_odBoxOk 5
      ⟨7231, 7255, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od5_g0_10 :
    m5b_33a_odBoxOk 5
      ⟨7255, 7279, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od5_g0_11 :
    m5b_33a_odBoxOk 5
      ⟨7279, 7303, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od5_g0_12 :
    m5b_33a_odBoxOk 5
      ⟨7303, 7327, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od5_g0_13 :
    m5b_33a_odBoxOk 5
      ⟨7327, 7351, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od5_g0_14 :
    m5b_33a_odBoxOk 5
      ⟨7351, 7375, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33a_od5_g0_15 :
    m5b_33a_odBoxOk 5
      ⟨7375, 7399, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_33a_od5_g0_boxes : List OddFastBox :=
  [⟨7015, 7039, 1024, 42, 10, 1, false⟩, ⟨7039, 7063, 1024, 42, 11, 1, false⟩,
   ⟨7063, 7087, 1024, 42, 11, 1, false⟩, ⟨7087, 7111, 1024, 42, 11, 1, false⟩,
   ⟨7111, 7135, 1024, 42, 11, 1, false⟩, ⟨7135, 7159, 1024, 42, 11, 1, false⟩,
   ⟨7159, 7183, 1024, 42, 11, 1, false⟩, ⟨7183, 7207, 1024, 41, 11, 1, false⟩,
   ⟨7207, 7231, 1024, 41, 11, 1, false⟩, ⟨7231, 7255, 1024, 41, 11, 1, false⟩,
   ⟨7255, 7279, 1024, 41, 11, 1, false⟩, ⟨7279, 7303, 1024, 41, 11, 1, false⟩,
   ⟨7303, 7327, 1024, 41, 11, 1, false⟩, ⟨7327, 7351, 1024, 41, 11, 1, false⟩,
   ⟨7351, 7375, 1024, 41, 11, 1, false⟩, ⟨7375, 7399, 1024, 41, 10, 1, false⟩]
private theorem m5b_33a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_33a_pPos m5b_33a_pNeg m5b_33a_pPosCol m5b_33a_pNegCol
      1021 1024 2630 2635 2000 5 48 1 7399 1024 7015 1024 m5b_33a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33a_od5_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_33a_od5_g0 :
    OnRect 1021 1024 2630 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_33a_alpha 48 1 5
        7015 1024 7399 1024) :=
  m5b_33a_gOddSeg 5 7015 1024 (by decide) 7399 1024 (by decide)
    m5b_33a_od5_g0_boxes rfl m5b_33a_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
