/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo07abbCore

/-!
# Tile-level gap boxes for `m7bblo_07abb` (windows the parent `pcp042` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7bblo_07abb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7bblo_07abb_m11 m7bblo_07abb_m12 m7bblo_07abb_m22
      m7bblo_07abb_m11Col m7bblo_07abb_m12Col m7bblo_07abb_m22Col
      m7bblo_07abb_hsI m7bblo_07abb_hσI m7bblo_07abb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 8228 8240 21435 21450 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7bblo_07abb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bblo_07abb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7bblo_07abb_m11 m7bblo_07abb_m12 m7bblo_07abb_m22
    m7bblo_07abb_m11Col m7bblo_07abb_m12Col m7bblo_07abb_m22Col
    (by decide) (by decide) (by decide) m7bblo_07abb_mat_ok
    m7bblo_07abb_m11Col_ok m7bblo_07abb_m12Col_ok m7bblo_07abb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7bblo_07abb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7bblo_07abb_pPos m7bblo_07abb_pNeg
      m7bblo_07abb_pPosCol m7bblo_07abb_pNegCol
      8228 8240 21435 21450 16000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 8228 8240 21435 21450 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bblo_07abb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7bblo_07abb_δ0I.Mem s35_scale
      (((21435 + 21450 - (8228 + 8240) : ℤ) : ℝ) / ((2 * 16000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7bblo_07abb_hδI.Mem s35_scale
      (((21450 - 21435 + (8240 - 8228) : ℤ) : ℝ) / ((2 * 16000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bblo_07abb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bblo_07abb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7bblo_07abb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7bblo_07abb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bblo_07abb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7bblo_07abb_psi_ok
    m7bblo_07abb_pPosCol_ok m7bblo_07abb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7bblo_07abb_ev4_g0_0 :
    m7bblo_07abb_evBoxOk 4
      ⟨5529, 5541, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_ev4_g0_1 :
    m7bblo_07abb_evBoxOk 4
      ⟨5541, 5553, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_ev4_g0_2 :
    m7bblo_07abb_evBoxOk 4
      ⟨5553, 5565, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_ev4_g0_3 :
    m7bblo_07abb_evBoxOk 4
      ⟨5565, 5577, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private def m7bblo_07abb_ev4_g0_boxes : List EvenFastBox :=
  [⟨5529, 5541, 1024, 22, 7, 1⟩, ⟨5541, 5553, 1024, 22, 6, 1⟩, ⟨5553, 5565, 1024, 22, 6, 1⟩,
   ⟨5565, 5577, 1024, 22, 6, 1⟩]
private theorem m7bblo_07abb_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_m11 m7bblo_07abb_m12 m7bblo_07abb_m22
      m7bblo_07abb_m11Col m7bblo_07abb_m12Col m7bblo_07abb_m22Col
      m7bblo_07abb_hsI m7bblo_07abb_hσI m7bblo_07abb_heI
      4 48 1 5577 1024 5529 1024 m7bblo_07abb_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7bblo_07abb_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7bblo_07abb_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m7bblo_07abb_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m7bblo_07abb_ev4_g0_3 <|
  checkEvenSegFast_nil (by decide)

private theorem m7bblo_07abb_ev4_g0 :
    OnRect 8228 8240 21435 21450 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7bblo_07abb_alpha 48 1 4
        5529 1024 5577 1024) :=
  m7bblo_07abb_gEvenSeg 4 5529 1024 (by decide) 5577 1024 (by decide)
    m7bblo_07abb_ev4_g0_boxes rfl m7bblo_07abb_ev4_g0_ok

private theorem m7bblo_07abb_ev6_g0_0 :
    m7bblo_07abb_evBoxOk 6
      ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_ev6_g0_1 :
    m7bblo_07abb_evBoxOk 6
      ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_ev6_g0_2 :
    m7bblo_07abb_evBoxOk 6
      ⟨1795, 1796, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private def m7bblo_07abb_ev6_g0_boxes : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 7, 1⟩, ⟨1793, 1795, 256, 21, 6, 1⟩, ⟨1795, 1796, 256, 25, 5, 1⟩]
private theorem m7bblo_07abb_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_m11 m7bblo_07abb_m12 m7bblo_07abb_m22
      m7bblo_07abb_m11Col m7bblo_07abb_m12Col m7bblo_07abb_m22Col
      m7bblo_07abb_hsI m7bblo_07abb_hσI m7bblo_07abb_heI
      6 48 1 1796 256 1792 256 m7bblo_07abb_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7bblo_07abb_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7bblo_07abb_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m7bblo_07abb_ev6_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m7bblo_07abb_ev6_g0 :
    OnRect 8228 8240 21435 21450 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7bblo_07abb_alpha 48 1 6
        1792 256 1796 256) :=
  m7bblo_07abb_gEvenSeg 6 1792 256 (by decide) 1796 256 (by decide)
    m7bblo_07abb_ev6_g0_boxes rfl m7bblo_07abb_ev6_g0_ok

private theorem m7bblo_07abb_od2_g0_0 :
    m7bblo_07abb_odBoxOk 2
      ⟨1761, 1777, 512, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_1 :
    m7bblo_07abb_odBoxOk 2
      ⟨1777, 1793, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_2 :
    m7bblo_07abb_odBoxOk 2
      ⟨1793, 1801, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_3 :
    m7bblo_07abb_odBoxOk 2
      ⟨1801, 1809, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_4 :
    m7bblo_07abb_odBoxOk 2
      ⟨1809, 1817, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_5 :
    m7bblo_07abb_odBoxOk 2
      ⟨1817, 1825, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_6 :
    m7bblo_07abb_odBoxOk 2
      ⟨1825, 1833, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_7 :
    m7bblo_07abb_odBoxOk 2
      ⟨1833, 1841, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_8 :
    m7bblo_07abb_odBoxOk 2
      ⟨1841, 1849, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_9 :
    m7bblo_07abb_odBoxOk 2
      ⟨1849, 1857, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_10 :
    m7bblo_07abb_odBoxOk 2
      ⟨1857, 1865, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_11 :
    m7bblo_07abb_odBoxOk 2
      ⟨1865, 1873, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_12 :
    m7bblo_07abb_odBoxOk 2
      ⟨1873, 1881, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_13 :
    m7bblo_07abb_odBoxOk 2
      ⟨1881, 1889, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_14 :
    m7bblo_07abb_odBoxOk 2
      ⟨1889, 1897, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_15 :
    m7bblo_07abb_odBoxOk 2
      ⟨1897, 1905, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_16 :
    m7bblo_07abb_odBoxOk 2
      ⟨1905, 1913, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_17 :
    m7bblo_07abb_odBoxOk 2
      ⟨1913, 1921, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_18 :
    m7bblo_07abb_odBoxOk 2
      ⟨1921, 1929, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_19 :
    m7bblo_07abb_odBoxOk 2
      ⟨1929, 1937, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_20 :
    m7bblo_07abb_odBoxOk 2
      ⟨1937, 1945, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_21 :
    m7bblo_07abb_odBoxOk 2
      ⟨1945, 1953, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_22 :
    m7bblo_07abb_odBoxOk 2
      ⟨1953, 1961, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_23 :
    m7bblo_07abb_odBoxOk 2
      ⟨1961, 1969, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_24 :
    m7bblo_07abb_odBoxOk 2
      ⟨1969, 1985, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_25 :
    m7bblo_07abb_odBoxOk 2
      ⟨1985, 2001, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_26 :
    m7bblo_07abb_odBoxOk 2
      ⟨2001, 2017, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_27 :
    m7bblo_07abb_odBoxOk 2
      ⟨2017, 2025, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_28 :
    m7bblo_07abb_odBoxOk 2
      ⟨2025, 2033, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_29 :
    m7bblo_07abb_odBoxOk 2
      ⟨2033, 2041, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_30 :
    m7bblo_07abb_odBoxOk 2
      ⟨2041, 2049, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_31 :
    m7bblo_07abb_odBoxOk 2
      ⟨2049, 2057, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_32 :
    m7bblo_07abb_odBoxOk 2
      ⟨2057, 2065, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_33 :
    m7bblo_07abb_odBoxOk 2
      ⟨2065, 2073, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_34 :
    m7bblo_07abb_odBoxOk 2
      ⟨2073, 2081, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_35 :
    m7bblo_07abb_odBoxOk 2
      ⟨2081, 2089, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_36 :
    m7bblo_07abb_odBoxOk 2
      ⟨2089, 2097, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_37 :
    m7bblo_07abb_odBoxOk 2
      ⟨2097, 2105, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_38 :
    m7bblo_07abb_odBoxOk 2
      ⟨2105, 2113, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_39 :
    m7bblo_07abb_odBoxOk 2
      ⟨2113, 2121, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_40 :
    m7bblo_07abb_odBoxOk 2
      ⟨2121, 2129, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_41 :
    m7bblo_07abb_odBoxOk 2
      ⟨2129, 2137, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_42 :
    m7bblo_07abb_odBoxOk 2
      ⟨2137, 2145, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_43 :
    m7bblo_07abb_odBoxOk 2
      ⟨2145, 2153, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_44 :
    m7bblo_07abb_odBoxOk 2
      ⟨2153, 2161, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_45 :
    m7bblo_07abb_odBoxOk 2
      ⟨2161, 2169, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_46 :
    m7bblo_07abb_odBoxOk 2
      ⟨2169, 2177, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_47 :
    m7bblo_07abb_odBoxOk 2
      ⟨2177, 2185, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_48 :
    m7bblo_07abb_odBoxOk 2
      ⟨2185, 2193, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_49 :
    m7bblo_07abb_odBoxOk 2
      ⟨2193, 2201, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_50 :
    m7bblo_07abb_odBoxOk 2
      ⟨2201, 2209, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_51 :
    m7bblo_07abb_odBoxOk 2
      ⟨2209, 2217, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_52 :
    m7bblo_07abb_odBoxOk 2
      ⟨2217, 2225, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_53 :
    m7bblo_07abb_odBoxOk 2
      ⟨2225, 2233, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_54 :
    m7bblo_07abb_odBoxOk 2
      ⟨2233, 2241, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_55 :
    m7bblo_07abb_odBoxOk 2
      ⟨2241, 2249, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_56 :
    m7bblo_07abb_odBoxOk 2
      ⟨2249, 2253, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_57 :
    m7bblo_07abb_odBoxOk 2
      ⟨2253, 2257, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_58 :
    m7bblo_07abb_odBoxOk 2
      ⟨2257, 2261, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_59 :
    m7bblo_07abb_odBoxOk 2
      ⟨2261, 2265, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_60 :
    m7bblo_07abb_odBoxOk 2
      ⟨2265, 2269, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_61 :
    m7bblo_07abb_odBoxOk 2
      ⟨2269, 2277, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_62 :
    m7bblo_07abb_odBoxOk 2
      ⟨2277, 2285, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_63 :
    m7bblo_07abb_odBoxOk 2
      ⟨2285, 2293, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_64 :
    m7bblo_07abb_odBoxOk 2
      ⟨2293, 2301, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_65 :
    m7bblo_07abb_odBoxOk 2
      ⟨2301, 2309, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_66 :
    m7bblo_07abb_odBoxOk 2
      ⟨2309, 2317, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_67 :
    m7bblo_07abb_odBoxOk 2
      ⟨2317, 2325, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_68 :
    m7bblo_07abb_odBoxOk 2
      ⟨2325, 2333, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_69 :
    m7bblo_07abb_odBoxOk 2
      ⟨2333, 2341, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_70 :
    m7bblo_07abb_odBoxOk 2
      ⟨2341, 2349, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_71 :
    m7bblo_07abb_odBoxOk 2
      ⟨2349, 2357, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_72 :
    m7bblo_07abb_odBoxOk 2
      ⟨2357, 2365, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_73 :
    m7bblo_07abb_odBoxOk 2
      ⟨2365, 2373, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_74 :
    m7bblo_07abb_odBoxOk 2
      ⟨2373, 2381, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_75 :
    m7bblo_07abb_odBoxOk 2
      ⟨2381, 2397, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_76 :
    m7bblo_07abb_odBoxOk 2
      ⟨2397, 2413, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_77 :
    m7bblo_07abb_odBoxOk 2
      ⟨2413, 2429, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_78 :
    m7bblo_07abb_odBoxOk 2
      ⟨2429, 2445, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_79 :
    m7bblo_07abb_odBoxOk 2
      ⟨2445, 2461, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_80 :
    m7bblo_07abb_odBoxOk 2
      ⟨2461, 2477, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_81 :
    m7bblo_07abb_odBoxOk 2
      ⟨2477, 2493, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_82 :
    m7bblo_07abb_odBoxOk 2
      ⟨2493, 2509, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_83 :
    m7bblo_07abb_odBoxOk 2
      ⟨2509, 2523, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_g0_84 :
    m7bblo_07abb_odBoxOk 2
      ⟨2523, 2537, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7bblo_07abb_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨1761, 1777, 512, 45, 11, 1, true⟩, ⟨1777, 1793, 512, 45, 12, 1, true⟩,
   ⟨1793, 1801, 512, 45, 11, 1, false⟩, ⟨1801, 1809, 512, 45, 11, 1, false⟩,
   ⟨1809, 1817, 512, 45, 11, 1, false⟩, ⟨1817, 1825, 512, 45, 11, 1, false⟩,
   ⟨1825, 1833, 512, 45, 11, 1, false⟩, ⟨1833, 1841, 512, 45, 12, 1, false⟩,
   ⟨1841, 1849, 512, 45, 12, 1, false⟩, ⟨1849, 1857, 512, 45, 12, 1, false⟩,
   ⟨1857, 1865, 512, 45, 12, 1, false⟩, ⟨1865, 1873, 512, 45, 12, 1, false⟩,
   ⟨1873, 1881, 512, 45, 12, 1, false⟩, ⟨1881, 1889, 512, 45, 12, 1, false⟩,
   ⟨1889, 1897, 512, 45, 12, 1, false⟩, ⟨1897, 1905, 512, 45, 12, 1, false⟩,
   ⟨1905, 1913, 512, 45, 12, 1, false⟩, ⟨1913, 1921, 512, 45, 12, 1, false⟩,
   ⟨1921, 1929, 512, 45, 12, 1, false⟩, ⟨1929, 1937, 512, 45, 12, 1, false⟩,
   ⟨1937, 1945, 512, 45, 12, 1, false⟩, ⟨1945, 1953, 512, 45, 12, 1, false⟩,
   ⟨1953, 1961, 512, 45, 12, 1, false⟩, ⟨1961, 1969, 512, 45, 12, 1, false⟩,
   ⟨1969, 1985, 512, 45, 15, 1, false⟩, ⟨1985, 2001, 512, 45, 15, 1, false⟩,
   ⟨2001, 2017, 512, 45, 15, 1, false⟩, ⟨2017, 2025, 512, 45, 12, 1, false⟩,
   ⟨2025, 2033, 512, 45, 12, 1, false⟩, ⟨2033, 2041, 512, 45, 12, 1, false⟩,
   ⟨2041, 2049, 512, 45, 12, 1, false⟩, ⟨2049, 2057, 512, 44, 12, 1, false⟩,
   ⟨2057, 2065, 512, 44, 12, 1, false⟩, ⟨2065, 2073, 512, 44, 12, 1, false⟩,
   ⟨2073, 2081, 512, 44, 12, 1, false⟩, ⟨2081, 2089, 512, 44, 12, 1, false⟩,
   ⟨2089, 2097, 512, 44, 12, 1, false⟩, ⟨2097, 2105, 512, 44, 12, 1, false⟩,
   ⟨2105, 2113, 512, 44, 12, 1, false⟩, ⟨2113, 2121, 512, 44, 12, 1, false⟩,
   ⟨2121, 2129, 512, 44, 13, 1, false⟩, ⟨2129, 2137, 512, 44, 13, 1, false⟩,
   ⟨2137, 2145, 512, 44, 13, 1, false⟩, ⟨2145, 2153, 512, 44, 13, 1, false⟩,
   ⟨2153, 2161, 512, 44, 13, 1, false⟩, ⟨2161, 2169, 512, 44, 13, 1, false⟩,
   ⟨2169, 2177, 512, 44, 13, 1, false⟩, ⟨2177, 2185, 512, 44, 13, 1, false⟩,
   ⟨2185, 2193, 512, 44, 13, 1, false⟩, ⟨2193, 2201, 512, 44, 14, 1, false⟩,
   ⟨2201, 2209, 512, 44, 14, 1, false⟩, ⟨2209, 2217, 512, 44, 14, 1, false⟩,
   ⟨2217, 2225, 512, 44, 15, 1, false⟩, ⟨2225, 2233, 512, 44, 15, 1, false⟩,
   ⟨2233, 2241, 512, 44, 15, 1, false⟩, ⟨2241, 2249, 512, 44, 16, 1, false⟩,
   ⟨2249, 2253, 512, 44, 13, 1, false⟩, ⟨2253, 2257, 512, 44, 13, 1, false⟩,
   ⟨2257, 2261, 512, 44, 13, 1, false⟩, ⟨2261, 2265, 512, 44, 13, 1, false⟩]
private def m7bblo_07abb_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨2265, 2269, 512, 44, 13, 1, false⟩, ⟨2269, 2277, 512, 44, 16, 1, false⟩,
   ⟨2277, 2285, 512, 44, 15, 1, false⟩, ⟨2285, 2293, 512, 44, 15, 1, false⟩,
   ⟨2293, 2301, 512, 44, 14, 1, false⟩, ⟨2301, 2309, 512, 44, 14, 1, false⟩,
   ⟨2309, 2317, 512, 44, 13, 1, false⟩, ⟨2317, 2325, 512, 44, 13, 1, false⟩,
   ⟨2325, 2333, 512, 44, 13, 1, false⟩, ⟨2333, 2341, 512, 44, 13, 1, false⟩,
   ⟨2341, 2349, 512, 44, 13, 1, false⟩, ⟨2349, 2357, 512, 44, 12, 1, false⟩,
   ⟨2357, 2365, 512, 44, 12, 1, false⟩, ⟨2365, 2373, 512, 44, 12, 1, false⟩,
   ⟨2373, 2381, 512, 44, 12, 1, false⟩, ⟨2381, 2397, 512, 44, 15, 1, false⟩,
   ⟨2397, 2413, 512, 44, 13, 1, false⟩, ⟨2413, 2429, 512, 44, 13, 1, false⟩,
   ⟨2429, 2445, 512, 44, 12, 1, false⟩, ⟨2445, 2461, 512, 44, 12, 1, false⟩,
   ⟨2461, 2477, 512, 44, 11, 1, false⟩, ⟨2477, 2493, 512, 44, 11, 1, false⟩,
   ⟨2493, 2509, 512, 44, 11, 1, false⟩, ⟨2509, 2523, 512, 44, 11, 1, false⟩,
   ⟨2523, 2537, 512, 44, 11, 1, false⟩]
private def m7bblo_07abb_od2_g0_boxes : List OddFastBox :=
  m7bblo_07abb_od2_g0_boxes_c0 ++ m7bblo_07abb_od2_g0_boxes_c1
private theorem m7bblo_07abb_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_pPos m7bblo_07abb_pNeg m7bblo_07abb_pPosCol m7bblo_07abb_pNegCol
      8228 8240 21435 21450 16000 2 48 1 2537 512
      2265 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_pPos m7bblo_07abb_pNeg m7bblo_07abb_pPosCol m7bblo_07abb_pNegCol
      8228 8240 21435 21450 16000 2 48 1 2537 512
      1761 512 (m7bblo_07abb_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_59 <|
  hr
private theorem m7bblo_07abb_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_pPos m7bblo_07abb_pNeg m7bblo_07abb_pPosCol m7bblo_07abb_pNegCol
      8228 8240 21435 21450 16000 2 48 1 2537 512
      2265 512 m7bblo_07abb_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od2_g0_84 <|
  checkOddSegFast_nil (by decide)
private theorem m7bblo_07abb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_pPos m7bblo_07abb_pNeg m7bblo_07abb_pPosCol m7bblo_07abb_pNegCol
      8228 8240 21435 21450 16000 2 48 1 2537 512
      1761 512 m7bblo_07abb_od2_g0_boxes = true :=
  m7bblo_07abb_od2_g0_ok_s0 <|
  m7bblo_07abb_od2_g0_ok_last

private theorem m7bblo_07abb_od2_g0 :
    OnRect 8228 8240 21435 21450 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bblo_07abb_alpha 48 1 2
        1761 512 2537 512) :=
  m7bblo_07abb_gOddSeg 2 1761 512 (by decide) 2537 512 (by decide)
    m7bblo_07abb_od2_g0_boxes rfl m7bblo_07abb_od2_g0_ok

private theorem m7bblo_07abb_od3_g0_0 :
    m7bblo_07abb_odBoxOk 3
      ⟨2073, 2089, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_1 :
    m7bblo_07abb_odBoxOk 3
      ⟨2089, 2105, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_2 :
    m7bblo_07abb_odBoxOk 3
      ⟨2105, 2121, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_3 :
    m7bblo_07abb_odBoxOk 3
      ⟨2121, 2137, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_4 :
    m7bblo_07abb_odBoxOk 3
      ⟨2137, 2153, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_5 :
    m7bblo_07abb_odBoxOk 3
      ⟨2153, 2169, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_6 :
    m7bblo_07abb_odBoxOk 3
      ⟨2169, 2185, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_7 :
    m7bblo_07abb_odBoxOk 3
      ⟨2185, 2201, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_8 :
    m7bblo_07abb_odBoxOk 3
      ⟨2201, 2217, 512, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_9 :
    m7bblo_07abb_odBoxOk 3
      ⟨2217, 2233, 512, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_10 :
    m7bblo_07abb_odBoxOk 3
      ⟨2233, 2241, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_11 :
    m7bblo_07abb_odBoxOk 3
      ⟨2241, 2249, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_12 :
    m7bblo_07abb_odBoxOk 3
      ⟨2249, 2257, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_13 :
    m7bblo_07abb_odBoxOk 3
      ⟨2257, 2265, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_14 :
    m7bblo_07abb_odBoxOk 3
      ⟨2265, 2273, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_15 :
    m7bblo_07abb_odBoxOk 3
      ⟨2273, 2281, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_16 :
    m7bblo_07abb_odBoxOk 3
      ⟨2281, 2289, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_17 :
    m7bblo_07abb_odBoxOk 3
      ⟨2289, 2297, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_18 :
    m7bblo_07abb_odBoxOk 3
      ⟨2297, 2305, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_19 :
    m7bblo_07abb_odBoxOk 3
      ⟨2305, 2313, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_20 :
    m7bblo_07abb_odBoxOk 3
      ⟨2313, 2321, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_21 :
    m7bblo_07abb_odBoxOk 3
      ⟨2321, 2329, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_22 :
    m7bblo_07abb_odBoxOk 3
      ⟨2329, 2337, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_23 :
    m7bblo_07abb_odBoxOk 3
      ⟨2337, 2345, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_24 :
    m7bblo_07abb_odBoxOk 3
      ⟨2345, 2353, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_25 :
    m7bblo_07abb_odBoxOk 3
      ⟨2353, 2361, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_26 :
    m7bblo_07abb_odBoxOk 3
      ⟨2361, 2369, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_27 :
    m7bblo_07abb_odBoxOk 3
      ⟨2369, 2377, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_28 :
    m7bblo_07abb_odBoxOk 3
      ⟨2377, 2385, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_29 :
    m7bblo_07abb_odBoxOk 3
      ⟨2385, 2393, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_30 :
    m7bblo_07abb_odBoxOk 3
      ⟨2393, 2401, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_31 :
    m7bblo_07abb_odBoxOk 3
      ⟨2401, 2409, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_32 :
    m7bblo_07abb_odBoxOk 3
      ⟨2409, 2417, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_33 :
    m7bblo_07abb_odBoxOk 3
      ⟨2417, 2425, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_34 :
    m7bblo_07abb_odBoxOk 3
      ⟨2425, 2433, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_35 :
    m7bblo_07abb_odBoxOk 3
      ⟨2433, 2441, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_36 :
    m7bblo_07abb_odBoxOk 3
      ⟨2441, 2449, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_37 :
    m7bblo_07abb_odBoxOk 3
      ⟨2449, 2457, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_38 :
    m7bblo_07abb_odBoxOk 3
      ⟨2457, 2473, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_39 :
    m7bblo_07abb_odBoxOk 3
      ⟨2473, 2489, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_40 :
    m7bblo_07abb_odBoxOk 3
      ⟨2489, 2505, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_41 :
    m7bblo_07abb_odBoxOk 3
      ⟨2505, 2521, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_42 :
    m7bblo_07abb_odBoxOk 3
      ⟨2521, 2537, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_43 :
    m7bblo_07abb_odBoxOk 3
      ⟨2537, 2553, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_44 :
    m7bblo_07abb_odBoxOk 3
      ⟨2553, 2569, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_45 :
    m7bblo_07abb_odBoxOk 3
      ⟨2569, 2585, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_46 :
    m7bblo_07abb_odBoxOk 3
      ⟨2585, 2601, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_47 :
    m7bblo_07abb_odBoxOk 3
      ⟨2601, 2617, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_48 :
    m7bblo_07abb_odBoxOk 3
      ⟨2617, 2633, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_49 :
    m7bblo_07abb_odBoxOk 3
      ⟨2633, 2649, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_50 :
    m7bblo_07abb_odBoxOk 3
      ⟨2649, 2665, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_51 :
    m7bblo_07abb_odBoxOk 3
      ⟨2665, 2681, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_52 :
    m7bblo_07abb_odBoxOk 3
      ⟨2681, 2697, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od3_g0_53 :
    m7bblo_07abb_odBoxOk 3
      ⟨2697, 2713, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m7bblo_07abb_od3_g0_boxes : List OddFastBox :=
  [⟨2073, 2089, 512, 44, 12, 1, true⟩, ⟨2089, 2105, 512, 44, 12, 1, true⟩,
   ⟨2105, 2121, 512, 44, 13, 1, true⟩, ⟨2121, 2137, 512, 44, 13, 1, true⟩,
   ⟨2137, 2153, 512, 44, 13, 1, true⟩, ⟨2153, 2169, 512, 44, 13, 1, true⟩,
   ⟨2169, 2185, 512, 44, 14, 1, true⟩, ⟨2185, 2201, 512, 44, 14, 1, true⟩,
   ⟨2201, 2217, 512, 44, 16, 1, true⟩, ⟨2217, 2233, 512, 44, 16, 4, true⟩,
   ⟨2233, 2241, 512, 44, 13, 1, true⟩, ⟨2241, 2249, 512, 44, 13, 1, true⟩,
   ⟨2249, 2257, 512, 44, 13, 1, true⟩, ⟨2257, 2265, 512, 44, 13, 1, true⟩,
   ⟨2265, 2273, 512, 44, 13, 1, true⟩, ⟨2273, 2281, 512, 44, 13, 1, true⟩,
   ⟨2281, 2289, 512, 44, 13, 1, true⟩, ⟨2289, 2297, 512, 44, 13, 1, true⟩,
   ⟨2297, 2305, 512, 44, 13, 1, true⟩, ⟨2305, 2313, 512, 44, 14, 1, false⟩,
   ⟨2313, 2321, 512, 44, 14, 1, false⟩, ⟨2321, 2329, 512, 44, 13, 1, false⟩,
   ⟨2329, 2337, 512, 44, 13, 1, false⟩, ⟨2337, 2345, 512, 44, 13, 1, false⟩,
   ⟨2345, 2353, 512, 44, 13, 1, false⟩, ⟨2353, 2361, 512, 44, 13, 1, false⟩,
   ⟨2361, 2369, 512, 44, 13, 1, false⟩, ⟨2369, 2377, 512, 44, 13, 1, false⟩,
   ⟨2377, 2385, 512, 44, 12, 1, false⟩, ⟨2385, 2393, 512, 44, 12, 1, false⟩,
   ⟨2393, 2401, 512, 44, 12, 1, false⟩, ⟨2401, 2409, 512, 44, 12, 1, false⟩,
   ⟨2409, 2417, 512, 44, 12, 1, false⟩, ⟨2417, 2425, 512, 44, 12, 1, false⟩,
   ⟨2425, 2433, 512, 44, 12, 1, false⟩, ⟨2433, 2441, 512, 44, 12, 1, false⟩,
   ⟨2441, 2449, 512, 44, 12, 1, false⟩, ⟨2449, 2457, 512, 44, 12, 1, false⟩,
   ⟨2457, 2473, 512, 44, 14, 1, false⟩, ⟨2473, 2489, 512, 44, 14, 1, false⟩,
   ⟨2489, 2505, 512, 44, 13, 1, false⟩, ⟨2505, 2521, 512, 44, 13, 1, false⟩,
   ⟨2521, 2537, 512, 44, 13, 1, false⟩, ⟨2537, 2553, 512, 44, 12, 1, false⟩,
   ⟨2553, 2569, 512, 44, 12, 1, false⟩, ⟨2569, 2585, 512, 43, 12, 1, false⟩,
   ⟨2585, 2601, 512, 43, 12, 1, false⟩, ⟨2601, 2617, 512, 43, 12, 1, false⟩,
   ⟨2617, 2633, 512, 43, 12, 1, false⟩, ⟨2633, 2649, 512, 43, 11, 1, false⟩,
   ⟨2649, 2665, 512, 43, 11, 1, false⟩, ⟨2665, 2681, 512, 43, 11, 1, false⟩,
   ⟨2681, 2697, 512, 43, 11, 1, false⟩, ⟨2697, 2713, 512, 43, 10, 1, false⟩]
private theorem m7bblo_07abb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_pPos m7bblo_07abb_pNeg m7bblo_07abb_pPosCol m7bblo_07abb_pNegCol
      8228 8240 21435 21450 16000 3 48 1 2713 512 2073 512 m7bblo_07abb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od3_g0_53 <|
  checkOddSegFast_nil (by decide)

private theorem m7bblo_07abb_od3_g0 :
    OnRect 8228 8240 21435 21450 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bblo_07abb_alpha 48 1 3
        2073 512 2713 512) :=
  m7bblo_07abb_gOddSeg 3 2073 512 (by decide) 2713 512 (by decide)
    m7bblo_07abb_od3_g0_boxes rfl m7bblo_07abb_od3_g0_ok

private theorem m7bblo_07abb_od4_g0_0 :
    m7bblo_07abb_odBoxOk 4
      ⟨6121, 6151, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od4_g0_1 :
    m7bblo_07abb_odBoxOk 4
      ⟨6151, 6166, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od4_g0_2 :
    m7bblo_07abb_odBoxOk 4
      ⟨6166, 6181, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od4_g0_3 :
    m7bblo_07abb_odBoxOk 4
      ⟨6181, 6196, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od4_g0_4 :
    m7bblo_07abb_odBoxOk 4
      ⟨6196, 6211, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od4_g0_5 :
    m7bblo_07abb_odBoxOk 4
      ⟨12422, 12437, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od4_g0_6 :
    m7bblo_07abb_odBoxOk 4
      ⟨12437, 12452, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od4_g0_7 :
    m7bblo_07abb_odBoxOk 4
      ⟨12452, 12467, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od4_g0_8 :
    m7bblo_07abb_odBoxOk 4
      ⟨12467, 12482, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od4_g0_9 :
    m7bblo_07abb_odBoxOk 4
      ⟨12482, 12497, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od4_g0_10 :
    m7bblo_07abb_odBoxOk 4
      ⟨12497, 12512, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od4_g0_11 :
    m7bblo_07abb_odBoxOk 4
      ⟨6256, 6271, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od4_g0_12 :
    m7bblo_07abb_odBoxOk 4
      ⟨6271, 6286, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od4_g0_13 :
    m7bblo_07abb_odBoxOk 4
      ⟨6286, 6301, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od4_g0_14 :
    m7bblo_07abb_odBoxOk 4
      ⟨6301, 6331, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od4_g0_15 :
    m7bblo_07abb_odBoxOk 4
      ⟨6331, 6361, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m7bblo_07abb_od4_g0_boxes : List OddFastBox :=
  [⟨6121, 6151, 1024, 43, 12, 1, false⟩, ⟨6151, 6166, 1024, 42, 11, 1, false⟩,
   ⟨6166, 6181, 1024, 42, 12, 1, false⟩, ⟨6181, 6196, 1024, 42, 13, 1, false⟩,
   ⟨6196, 6211, 1024, 42, 15, 1, false⟩, ⟨12422, 12437, 2048, 48, 13, 1, false⟩,
   ⟨12437, 12452, 2048, 48, 14, 1, false⟩, ⟨12452, 12467, 2048, 48, 15, 1, false⟩,
   ⟨12467, 12482, 2048, 48, 15, 1, false⟩, ⟨12482, 12497, 2048, 48, 14, 1, false⟩,
   ⟨12497, 12512, 2048, 48, 13, 1, false⟩, ⟨6256, 6271, 1024, 42, 15, 1, false⟩,
   ⟨6271, 6286, 1024, 42, 13, 1, false⟩, ⟨6286, 6301, 1024, 42, 12, 1, false⟩,
   ⟨6301, 6331, 1024, 42, 14, 1, false⟩, ⟨6331, 6361, 1024, 42, 11, 1, false⟩]
private theorem m7bblo_07abb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_pPos m7bblo_07abb_pNeg m7bblo_07abb_pPosCol m7bblo_07abb_pNegCol
      8228 8240 21435 21450 16000 4 48 1 6361 1024 6121 1024 m7bblo_07abb_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od4_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m7bblo_07abb_od4_g0 :
    OnRect 8228 8240 21435 21450 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bblo_07abb_alpha 48 1 4
        6121 1024 6361 1024) :=
  m7bblo_07abb_gOddSeg 4 6121 1024 (by decide) 6361 1024 (by decide)
    m7bblo_07abb_od4_g0_boxes rfl m7bblo_07abb_od4_g0_ok

private theorem m7bblo_07abb_od5_g0_0 :
    m7bblo_07abb_odBoxOk 5
      ⟨6485, 6517, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_1 :
    m7bblo_07abb_odBoxOk 5
      ⟨6517, 6549, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_2 :
    m7bblo_07abb_odBoxOk 5
      ⟨6549, 6581, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_3 :
    m7bblo_07abb_odBoxOk 5
      ⟨6581, 6613, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_4 :
    m7bblo_07abb_odBoxOk 5
      ⟨6613, 6645, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_5 :
    m7bblo_07abb_odBoxOk 5
      ⟨6645, 6677, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_6 :
    m7bblo_07abb_odBoxOk 5
      ⟨6677, 6693, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_7 :
    m7bblo_07abb_odBoxOk 5
      ⟨6693, 6709, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_8 :
    m7bblo_07abb_odBoxOk 5
      ⟨6709, 6725, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_9 :
    m7bblo_07abb_odBoxOk 5
      ⟨6725, 6741, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_10 :
    m7bblo_07abb_odBoxOk 5
      ⟨6741, 6773, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_11 :
    m7bblo_07abb_odBoxOk 5
      ⟨6773, 6805, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_12 :
    m7bblo_07abb_odBoxOk 5
      ⟨6805, 6837, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_13 :
    m7bblo_07abb_odBoxOk 5
      ⟨6837, 6869, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_14 :
    m7bblo_07abb_odBoxOk 5
      ⟨6869, 6901, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_15 :
    m7bblo_07abb_odBoxOk 5
      ⟨6901, 6933, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_16 :
    m7bblo_07abb_odBoxOk 5
      ⟨6933, 6965, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_17 :
    m7bblo_07abb_odBoxOk 5
      ⟨6965, 6997, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_18 :
    m7bblo_07abb_odBoxOk 5
      ⟨6997, 7029, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_19 :
    m7bblo_07abb_odBoxOk 5
      ⟨7029, 7061, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_20 :
    m7bblo_07abb_odBoxOk 5
      ⟨7061, 7093, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_21 :
    m7bblo_07abb_odBoxOk 5
      ⟨7093, 7125, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_22 :
    m7bblo_07abb_odBoxOk 5
      ⟨7125, 7157, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_23 :
    m7bblo_07abb_odBoxOk 5
      ⟨7157, 7189, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_24 :
    m7bblo_07abb_odBoxOk 5
      ⟨7189, 7221, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_25 :
    m7bblo_07abb_odBoxOk 5
      ⟨7221, 7253, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_26 :
    m7bblo_07abb_odBoxOk 5
      ⟨7253, 7285, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_27 :
    m7bblo_07abb_odBoxOk 5
      ⟨7285, 7317, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od5_g0_28 :
    m7bblo_07abb_odBoxOk 5
      ⟨7317, 7365, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def m7bblo_07abb_od5_g0_boxes : List OddFastBox :=
  [⟨6485, 6517, 1024, 42, 12, 1, true⟩, ⟨6517, 6549, 1024, 42, 13, 1, true⟩,
   ⟨6549, 6581, 1024, 42, 13, 1, true⟩, ⟨6581, 6613, 1024, 42, 13, 1, true⟩,
   ⟨6613, 6645, 1024, 42, 13, 1, true⟩, ⟨6645, 6677, 1024, 42, 13, 1, true⟩,
   ⟨6677, 6693, 1024, 42, 12, 1, false⟩, ⟨6693, 6709, 1024, 42, 11, 1, false⟩,
   ⟨6709, 6725, 1024, 42, 11, 1, false⟩, ⟨6725, 6741, 1024, 42, 11, 1, false⟩,
   ⟨6741, 6773, 1024, 42, 14, 1, false⟩, ⟨6773, 6805, 1024, 42, 13, 1, false⟩,
   ⟨6805, 6837, 1024, 42, 12, 1, false⟩, ⟨6837, 6869, 1024, 42, 12, 1, false⟩,
   ⟨6869, 6901, 1024, 42, 12, 1, false⟩, ⟨6901, 6933, 1024, 42, 12, 1, false⟩,
   ⟨6933, 6965, 1024, 42, 12, 1, false⟩, ⟨6965, 6997, 1024, 42, 12, 1, false⟩,
   ⟨6997, 7029, 1024, 42, 12, 1, false⟩, ⟨7029, 7061, 1024, 42, 12, 1, false⟩,
   ⟨7061, 7093, 1024, 42, 12, 1, false⟩, ⟨7093, 7125, 1024, 42, 12, 1, false⟩,
   ⟨7125, 7157, 1024, 42, 12, 1, false⟩, ⟨7157, 7189, 1024, 42, 12, 1, false⟩,
   ⟨7189, 7221, 1024, 41, 12, 1, false⟩, ⟨7221, 7253, 1024, 41, 12, 1, false⟩,
   ⟨7253, 7285, 1024, 41, 11, 1, false⟩, ⟨7285, 7317, 1024, 41, 11, 1, false⟩,
   ⟨7317, 7365, 1024, 41, 13, 1, false⟩]
private theorem m7bblo_07abb_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_pPos m7bblo_07abb_pNeg m7bblo_07abb_pPosCol m7bblo_07abb_pNegCol
      8228 8240 21435 21450 16000 5 48 1 7365 1024 6485 1024 m7bblo_07abb_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od5_g0_28 <|
  checkOddSegFast_nil (by decide)

private theorem m7bblo_07abb_od5_g0 :
    OnRect 8228 8240 21435 21450 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bblo_07abb_alpha 48 1 5
        6485 1024 7365 1024) :=
  m7bblo_07abb_gOddSeg 5 6485 1024 (by decide) 7365 1024 (by decide)
    m7bblo_07abb_od5_g0_boxes rfl m7bblo_07abb_od5_g0_ok

private theorem m7bblo_07abb_od6_g0_0 :
    m7bblo_07abb_odBoxOk 6
      ⟨3895, 3905, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od6_g0_1 :
    m7bblo_07abb_odBoxOk 6
      ⟨3905, 3915, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od6_g0_2 :
    m7bblo_07abb_odBoxOk 6
      ⟨3915, 3925, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od6_g0_3 :
    m7bblo_07abb_odBoxOk 6
      ⟨3925, 3935, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m7bblo_07abb_od6_g0_boxes : List OddFastBox :=
  [⟨3895, 3905, 512, 41, 11, 1, false⟩, ⟨3905, 3915, 512, 41, 11, 1, false⟩,
   ⟨3915, 3925, 512, 41, 11, 1, false⟩, ⟨3925, 3935, 512, 41, 11, 1, false⟩]
private theorem m7bblo_07abb_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_pPos m7bblo_07abb_pNeg m7bblo_07abb_pPosCol m7bblo_07abb_pNegCol
      8228 8240 21435 21450 16000 6 48 1 3935 512 3895 512 m7bblo_07abb_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7bblo_07abb_od6_g0 :
    OnRect 8228 8240 21435 21450 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bblo_07abb_alpha 48 1 6
        3895 512 3935 512) :=
  m7bblo_07abb_gOddSeg 6 3895 512 (by decide) 3935 512 (by decide)
    m7bblo_07abb_od6_g0_boxes rfl m7bblo_07abb_od6_g0_ok

private theorem m7bblo_07abb_od7_g0_0 :
    m7bblo_07abb_odBoxOk 7
      ⟨4438, 4451, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od7_g0_1 :
    m7bblo_07abb_odBoxOk 7
      ⟨4451, 4464, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od7_g0_2 :
    m7bblo_07abb_odBoxOk 7
      ⟨4464, 4477, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od7_g0_3 :
    m7bblo_07abb_odBoxOk 7
      ⟨4477, 4490, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od7_g0_4 :
    m7bblo_07abb_odBoxOk 7
      ⟨4490, 4503, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od7_g0_5 :
    m7bblo_07abb_odBoxOk 7
      ⟨4503, 4516, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od7_g0_6 :
    m7bblo_07abb_odBoxOk 7
      ⟨4516, 4529, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od7_g0_7 :
    m7bblo_07abb_odBoxOk 7
      ⟨4529, 4542, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private def m7bblo_07abb_od7_g0_boxes : List OddFastBox :=
  [⟨4438, 4451, 512, 40, 12, 1, false⟩, ⟨4451, 4464, 512, 40, 12, 1, false⟩,
   ⟨4464, 4477, 512, 40, 13, 1, false⟩, ⟨4477, 4490, 512, 40, 13, 1, false⟩,
   ⟨4490, 4503, 512, 40, 13, 1, false⟩, ⟨4503, 4516, 512, 40, 12, 1, false⟩,
   ⟨4516, 4529, 512, 40, 12, 1, false⟩, ⟨4529, 4542, 512, 40, 11, 1, false⟩]
private theorem m7bblo_07abb_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_pPos m7bblo_07abb_pNeg m7bblo_07abb_pPosCol m7bblo_07abb_pNegCol
      8228 8240 21435 21450 16000 7 48 1 4542 512 4438 512 m7bblo_07abb_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od7_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od7_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od7_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od7_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od7_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m7bblo_07abb_od7_g0 :
    OnRect 8228 8240 21435 21450 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bblo_07abb_alpha 48 1 7
        4438 512 4542 512) :=
  m7bblo_07abb_gOddSeg 7 4438 512 (by decide) 4542 512 (by decide)
    m7bblo_07abb_od7_g0_boxes rfl m7bblo_07abb_od7_g0_ok

private theorem m7bblo_07abb_od8_g0_0 :
    m7bblo_07abb_odBoxOk 8
      ⟨10373, 10393, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od8_g0_1 :
    m7bblo_07abb_odBoxOk 8
      ⟨10393, 10413, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od8_g0_2 :
    m7bblo_07abb_odBoxOk 8
      ⟨10413, 10433, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od8_g0_3 :
    m7bblo_07abb_odBoxOk 8
      ⟨10433, 10453, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private def m7bblo_07abb_od8_g0_boxes : List OddFastBox :=
  [⟨10373, 10393, 1024, 38, 11, 1, false⟩, ⟨10393, 10413, 1024, 38, 11, 1, false⟩,
   ⟨10413, 10433, 1024, 38, 11, 1, false⟩, ⟨10433, 10453, 1024, 38, 11, 1, false⟩]
private theorem m7bblo_07abb_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_pPos m7bblo_07abb_pNeg m7bblo_07abb_pPosCol m7bblo_07abb_pNegCol
      8228 8240 21435 21450 16000 8 48 1 10453 1024 10373 1024 m7bblo_07abb_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_07abb_od8_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7bblo_07abb_od8_g0 :
    OnRect 8228 8240 21435 21450 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bblo_07abb_alpha 48 1 8
        10373 1024 10453 1024) :=
  m7bblo_07abb_gOddSeg 8 10373 1024 (by decide) 10453 1024 (by decide)
    m7bblo_07abb_od8_g0_boxes rfl m7bblo_07abb_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
