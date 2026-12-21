/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo10bbaCore

/-!
# Tile-level gap boxes for `m7bblo_10bba` (windows the parent `pcp088` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7bblo_10bba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7bblo_10bba_m11 m7bblo_10bba_m12 m7bblo_10bba_m22
      m7bblo_10bba_m11Col m7bblo_10bba_m12Col m7bblo_10bba_m22Col
      m7bblo_10bba_hsI m7bblo_10bba_hσI m7bblo_10bba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 8228 8240 21630 21645 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7bblo_10bba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bblo_10bba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7bblo_10bba_m11 m7bblo_10bba_m12 m7bblo_10bba_m22
    m7bblo_10bba_m11Col m7bblo_10bba_m12Col m7bblo_10bba_m22Col
    (by decide) (by decide) (by decide) m7bblo_10bba_mat_ok
    m7bblo_10bba_m11Col_ok m7bblo_10bba_m12Col_ok m7bblo_10bba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7bblo_10bba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7bblo_10bba_pPos m7bblo_10bba_pNeg
      m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 8228 8240 21630 21645 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bblo_10bba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7bblo_10bba_δ0I.Mem s35_scale
      (((21630 + 21645 - (8228 + 8240) : ℤ) : ℝ) / ((2 * 16000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7bblo_10bba_hδI.Mem s35_scale
      (((21645 - 21630 + (8240 - 8228) : ℤ) : ℝ) / ((2 * 16000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bblo_10bba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bblo_10bba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7bblo_10bba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7bblo_10bba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bblo_10bba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7bblo_10bba_psi_ok
    m7bblo_10bba_pPosCol_ok m7bblo_10bba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7bblo_10bba_ev6_g0_0 :
    m7bblo_10bba_evBoxOk 6
      ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_ev6_g0_1 :
    m7bblo_10bba_evBoxOk 6
      ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_ev6_g0_2 :
    m7bblo_10bba_evBoxOk 6
      ⟨1795, 1796, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private def m7bblo_10bba_ev6_g0_boxes : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 7, 1⟩, ⟨1793, 1795, 256, 21, 6, 1⟩, ⟨1795, 1796, 256, 25, 5, 1⟩]
private theorem m7bblo_10bba_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_m11 m7bblo_10bba_m12 m7bblo_10bba_m22
      m7bblo_10bba_m11Col m7bblo_10bba_m12Col m7bblo_10bba_m22Col
      m7bblo_10bba_hsI m7bblo_10bba_hσI m7bblo_10bba_heI
      6 48 1 1796 256 1792 256 m7bblo_10bba_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7bblo_10bba_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7bblo_10bba_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m7bblo_10bba_ev6_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m7bblo_10bba_ev6_g0 :
    OnRect 8228 8240 21630 21645 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7bblo_10bba_alpha 48 1 6
        1792 256 1796 256) :=
  m7bblo_10bba_gEvenSeg 6 1792 256 (by decide) 1796 256 (by decide)
    m7bblo_10bba_ev6_g0_boxes rfl m7bblo_10bba_ev6_g0_ok

private theorem m7bblo_10bba_od2_g0_0 :
    m7bblo_10bba_odBoxOk 2
      ⟨1809, 1817, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_1 :
    m7bblo_10bba_odBoxOk 2
      ⟨1817, 1825, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_2 :
    m7bblo_10bba_odBoxOk 2
      ⟨1825, 1833, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_3 :
    m7bblo_10bba_odBoxOk 2
      ⟨1833, 1841, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_4 :
    m7bblo_10bba_odBoxOk 2
      ⟨1841, 1849, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_5 :
    m7bblo_10bba_odBoxOk 2
      ⟨1849, 1857, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_6 :
    m7bblo_10bba_odBoxOk 2
      ⟨1857, 1865, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_7 :
    m7bblo_10bba_odBoxOk 2
      ⟨1865, 1873, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_8 :
    m7bblo_10bba_odBoxOk 2
      ⟨1873, 1881, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_9 :
    m7bblo_10bba_odBoxOk 2
      ⟨1881, 1889, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_10 :
    m7bblo_10bba_odBoxOk 2
      ⟨1889, 1897, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_11 :
    m7bblo_10bba_odBoxOk 2
      ⟨1897, 1905, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_12 :
    m7bblo_10bba_odBoxOk 2
      ⟨1905, 1913, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_13 :
    m7bblo_10bba_odBoxOk 2
      ⟨1913, 1921, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_14 :
    m7bblo_10bba_odBoxOk 2
      ⟨1921, 1929, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_15 :
    m7bblo_10bba_odBoxOk 2
      ⟨1929, 1937, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_16 :
    m7bblo_10bba_odBoxOk 2
      ⟨1937, 1945, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_17 :
    m7bblo_10bba_odBoxOk 2
      ⟨1945, 1953, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_18 :
    m7bblo_10bba_odBoxOk 2
      ⟨1953, 1961, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_19 :
    m7bblo_10bba_odBoxOk 2
      ⟨1961, 1969, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_20 :
    m7bblo_10bba_odBoxOk 2
      ⟨1969, 1977, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_21 :
    m7bblo_10bba_odBoxOk 2
      ⟨1977, 1985, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_22 :
    m7bblo_10bba_odBoxOk 2
      ⟨1985, 1993, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_23 :
    m7bblo_10bba_odBoxOk 2
      ⟨1993, 2001, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_24 :
    m7bblo_10bba_odBoxOk 2
      ⟨2001, 2009, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_25 :
    m7bblo_10bba_odBoxOk 2
      ⟨2009, 2017, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_26 :
    m7bblo_10bba_odBoxOk 2
      ⟨2017, 2025, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_27 :
    m7bblo_10bba_odBoxOk 2
      ⟨2025, 2033, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_28 :
    m7bblo_10bba_odBoxOk 2
      ⟨2033, 2041, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_29 :
    m7bblo_10bba_odBoxOk 2
      ⟨2041, 2049, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_30 :
    m7bblo_10bba_odBoxOk 2
      ⟨2049, 2057, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_31 :
    m7bblo_10bba_odBoxOk 2
      ⟨2057, 2065, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_32 :
    m7bblo_10bba_odBoxOk 2
      ⟨2065, 2073, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_33 :
    m7bblo_10bba_odBoxOk 2
      ⟨2073, 2081, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_34 :
    m7bblo_10bba_odBoxOk 2
      ⟨2081, 2089, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_35 :
    m7bblo_10bba_odBoxOk 2
      ⟨2089, 2097, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_36 :
    m7bblo_10bba_odBoxOk 2
      ⟨2097, 2105, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_37 :
    m7bblo_10bba_odBoxOk 2
      ⟨2105, 2113, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_38 :
    m7bblo_10bba_odBoxOk 2
      ⟨2113, 2121, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_39 :
    m7bblo_10bba_odBoxOk 2
      ⟨2121, 2129, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_40 :
    m7bblo_10bba_odBoxOk 2
      ⟨2129, 2137, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_41 :
    m7bblo_10bba_odBoxOk 2
      ⟨2137, 2145, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_42 :
    m7bblo_10bba_odBoxOk 2
      ⟨2145, 2153, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_43 :
    m7bblo_10bba_odBoxOk 2
      ⟨2153, 2161, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_44 :
    m7bblo_10bba_odBoxOk 2
      ⟨2161, 2169, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_45 :
    m7bblo_10bba_odBoxOk 2
      ⟨2169, 2177, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_46 :
    m7bblo_10bba_odBoxOk 2
      ⟨2177, 2185, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_47 :
    m7bblo_10bba_odBoxOk 2
      ⟨2185, 2193, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_48 :
    m7bblo_10bba_odBoxOk 2
      ⟨2193, 2201, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_49 :
    m7bblo_10bba_odBoxOk 2
      ⟨2201, 2209, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_50 :
    m7bblo_10bba_odBoxOk 2
      ⟨2209, 2217, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_51 :
    m7bblo_10bba_odBoxOk 2
      ⟨2217, 2225, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_52 :
    m7bblo_10bba_odBoxOk 2
      ⟨2225, 2233, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_53 :
    m7bblo_10bba_odBoxOk 2
      ⟨2233, 2241, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_54 :
    m7bblo_10bba_odBoxOk 2
      ⟨2241, 2249, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_55 :
    m7bblo_10bba_odBoxOk 2
      ⟨2249, 2257, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_56 :
    m7bblo_10bba_odBoxOk 2
      ⟨2257, 2265, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_57 :
    m7bblo_10bba_odBoxOk 2
      ⟨2265, 2273, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_58 :
    m7bblo_10bba_odBoxOk 2
      ⟨2273, 2281, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_59 :
    m7bblo_10bba_odBoxOk 2
      ⟨2281, 2289, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_60 :
    m7bblo_10bba_odBoxOk 2
      ⟨2289, 2297, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_61 :
    m7bblo_10bba_odBoxOk 2
      ⟨2297, 2305, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_62 :
    m7bblo_10bba_odBoxOk 2
      ⟨2305, 2313, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_63 :
    m7bblo_10bba_odBoxOk 2
      ⟨2313, 2321, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_64 :
    m7bblo_10bba_odBoxOk 2
      ⟨2321, 2329, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_65 :
    m7bblo_10bba_odBoxOk 2
      ⟨2329, 2337, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_66 :
    m7bblo_10bba_odBoxOk 2
      ⟨2337, 2345, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_67 :
    m7bblo_10bba_odBoxOk 2
      ⟨2345, 2353, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_68 :
    m7bblo_10bba_odBoxOk 2
      ⟨2353, 2369, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_69 :
    m7bblo_10bba_odBoxOk 2
      ⟨2369, 2385, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_70 :
    m7bblo_10bba_odBoxOk 2
      ⟨2385, 2401, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_g0_71 :
    m7bblo_10bba_odBoxOk 2
      ⟨2401, 2417, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m7bblo_10bba_od2_g0_boxes : List OddFastBox :=
  [⟨1809, 1817, 512, 45, 12, 1, false⟩, ⟨1817, 1825, 512, 45, 12, 1, false⟩,
   ⟨1825, 1833, 512, 45, 12, 1, false⟩, ⟨1833, 1841, 512, 45, 13, 1, false⟩,
   ⟨1841, 1849, 512, 45, 13, 1, false⟩, ⟨1849, 1857, 512, 45, 13, 1, false⟩,
   ⟨1857, 1865, 512, 45, 13, 1, false⟩, ⟨1865, 1873, 512, 45, 13, 1, false⟩,
   ⟨1873, 1881, 512, 45, 13, 1, false⟩, ⟨1881, 1889, 512, 45, 13, 1, false⟩,
   ⟨1889, 1897, 512, 45, 13, 1, false⟩, ⟨1897, 1905, 512, 45, 13, 1, false⟩,
   ⟨1905, 1913, 512, 45, 13, 1, false⟩, ⟨1913, 1921, 512, 45, 13, 1, false⟩,
   ⟨1921, 1929, 512, 45, 13, 1, false⟩, ⟨1929, 1937, 512, 45, 13, 1, false⟩,
   ⟨1937, 1945, 512, 45, 13, 1, false⟩, ⟨1945, 1953, 512, 45, 13, 1, false⟩,
   ⟨1953, 1961, 512, 45, 13, 1, false⟩, ⟨1961, 1969, 512, 45, 13, 1, false⟩,
   ⟨1969, 1977, 512, 45, 13, 1, false⟩, ⟨1977, 1985, 512, 45, 13, 1, false⟩,
   ⟨1985, 1993, 512, 45, 13, 1, false⟩, ⟨1993, 2001, 512, 45, 13, 1, false⟩,
   ⟨2001, 2009, 512, 45, 13, 1, false⟩, ⟨2009, 2017, 512, 45, 13, 1, false⟩,
   ⟨2017, 2025, 512, 45, 13, 1, false⟩, ⟨2025, 2033, 512, 45, 13, 1, false⟩,
   ⟨2033, 2041, 512, 45, 13, 1, false⟩, ⟨2041, 2049, 512, 45, 13, 1, false⟩,
   ⟨2049, 2057, 512, 44, 13, 1, false⟩, ⟨2057, 2065, 512, 44, 13, 1, false⟩,
   ⟨2065, 2073, 512, 44, 13, 1, false⟩, ⟨2073, 2081, 512, 44, 13, 1, false⟩,
   ⟨2081, 2089, 512, 44, 13, 1, false⟩, ⟨2089, 2097, 512, 44, 13, 1, false⟩,
   ⟨2097, 2105, 512, 44, 13, 1, false⟩, ⟨2105, 2113, 512, 44, 13, 1, false⟩,
   ⟨2113, 2121, 512, 44, 13, 1, false⟩, ⟨2121, 2129, 512, 44, 14, 1, false⟩,
   ⟨2129, 2137, 512, 44, 14, 1, false⟩, ⟨2137, 2145, 512, 44, 14, 1, false⟩,
   ⟨2145, 2153, 512, 44, 14, 1, false⟩, ⟨2153, 2161, 512, 44, 14, 1, false⟩,
   ⟨2161, 2169, 512, 44, 14, 1, false⟩, ⟨2169, 2177, 512, 44, 14, 1, false⟩,
   ⟨2177, 2185, 512, 44, 14, 1, false⟩, ⟨2185, 2193, 512, 44, 15, 1, false⟩,
   ⟨2193, 2201, 512, 44, 15, 1, false⟩, ⟨2201, 2209, 512, 44, 15, 1, false⟩,
   ⟨2209, 2217, 512, 44, 15, 1, false⟩, ⟨2217, 2225, 512, 44, 14, 1, false⟩,
   ⟨2225, 2233, 512, 44, 14, 1, false⟩, ⟨2233, 2241, 512, 44, 14, 1, false⟩,
   ⟨2241, 2249, 512, 44, 14, 1, false⟩, ⟨2249, 2257, 512, 44, 14, 1, false⟩,
   ⟨2257, 2265, 512, 44, 14, 1, false⟩, ⟨2265, 2273, 512, 44, 13, 1, false⟩,
   ⟨2273, 2281, 512, 44, 13, 1, false⟩, ⟨2281, 2289, 512, 44, 13, 1, false⟩,
   ⟨2289, 2297, 512, 44, 13, 1, false⟩, ⟨2297, 2305, 512, 44, 13, 1, false⟩,
   ⟨2305, 2313, 512, 44, 13, 1, false⟩, ⟨2313, 2321, 512, 44, 12, 1, false⟩,
   ⟨2321, 2329, 512, 44, 12, 1, false⟩, ⟨2329, 2337, 512, 44, 12, 1, false⟩,
   ⟨2337, 2345, 512, 44, 12, 1, false⟩, ⟨2345, 2353, 512, 44, 12, 1, false⟩,
   ⟨2353, 2369, 512, 44, 14, 1, false⟩, ⟨2369, 2385, 512, 44, 13, 1, false⟩,
   ⟨2385, 2401, 512, 44, 13, 1, false⟩, ⟨2401, 2417, 512, 44, 12, 1, false⟩]
private theorem m7bblo_10bba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 2 48 1 2417 512 1809 512 m7bblo_10bba_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od2_g0_71 <|
  checkOddSegFast_nil (by decide)

private theorem m7bblo_10bba_od2_g0 :
    OnRect 8228 8240 21630 21645 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bblo_10bba_alpha 48 1 2
        1809 512 2417 512) :=
  m7bblo_10bba_gOddSeg 2 1809 512 (by decide) 2417 512 (by decide)
    m7bblo_10bba_od2_g0_boxes rfl m7bblo_10bba_od2_g0_ok

private theorem m7bblo_10bba_od3_g0_0 :
    m7bblo_10bba_odBoxOk 3
      ⟨1109, 1117, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_1 :
    m7bblo_10bba_odBoxOk 3
      ⟨1117, 1125, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_2 :
    m7bblo_10bba_odBoxOk 3
      ⟨1125, 1133, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_3 :
    m7bblo_10bba_odBoxOk 3
      ⟨1133, 1141, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_4 :
    m7bblo_10bba_odBoxOk 3
      ⟨1141, 1149, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_5 :
    m7bblo_10bba_odBoxOk 3
      ⟨1149, 1157, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_6 :
    m7bblo_10bba_odBoxOk 3
      ⟨1157, 1161, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_7 :
    m7bblo_10bba_odBoxOk 3
      ⟨1161, 1165, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_8 :
    m7bblo_10bba_odBoxOk 3
      ⟨1165, 1169, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_9 :
    m7bblo_10bba_odBoxOk 3
      ⟨1169, 1173, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_10 :
    m7bblo_10bba_odBoxOk 3
      ⟨1173, 1177, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_11 :
    m7bblo_10bba_odBoxOk 3
      ⟨1177, 1181, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_12 :
    m7bblo_10bba_odBoxOk 3
      ⟨1181, 1185, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_13 :
    m7bblo_10bba_odBoxOk 3
      ⟨1185, 1189, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_14 :
    m7bblo_10bba_odBoxOk 3
      ⟨1189, 1193, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_15 :
    m7bblo_10bba_odBoxOk 3
      ⟨1193, 1197, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_16 :
    m7bblo_10bba_odBoxOk 3
      ⟨1197, 1201, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_17 :
    m7bblo_10bba_odBoxOk 3
      ⟨1201, 1205, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_18 :
    m7bblo_10bba_odBoxOk 3
      ⟨1205, 1209, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_19 :
    m7bblo_10bba_odBoxOk 3
      ⟨1209, 1213, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_20 :
    m7bblo_10bba_odBoxOk 3
      ⟨1213, 1217, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_21 :
    m7bblo_10bba_odBoxOk 3
      ⟨1217, 1221, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_22 :
    m7bblo_10bba_odBoxOk 3
      ⟨1221, 1225, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_23 :
    m7bblo_10bba_odBoxOk 3
      ⟨1225, 1229, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_24 :
    m7bblo_10bba_odBoxOk 3
      ⟨1229, 1233, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_25 :
    m7bblo_10bba_odBoxOk 3
      ⟨1233, 1237, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_26 :
    m7bblo_10bba_odBoxOk 3
      ⟨1237, 1241, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_27 :
    m7bblo_10bba_odBoxOk 3
      ⟨1241, 1245, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_28 :
    m7bblo_10bba_odBoxOk 3
      ⟨1245, 1249, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_29 :
    m7bblo_10bba_odBoxOk 3
      ⟨1249, 1253, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_30 :
    m7bblo_10bba_odBoxOk 3
      ⟨1253, 1257, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_31 :
    m7bblo_10bba_odBoxOk 3
      ⟨1257, 1261, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_32 :
    m7bblo_10bba_odBoxOk 3
      ⟨1261, 1265, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_33 :
    m7bblo_10bba_odBoxOk 3
      ⟨1265, 1269, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_34 :
    m7bblo_10bba_odBoxOk 3
      ⟨1269, 1273, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_35 :
    m7bblo_10bba_odBoxOk 3
      ⟨1273, 1277, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_36 :
    m7bblo_10bba_odBoxOk 3
      ⟨1277, 1285, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_37 :
    m7bblo_10bba_odBoxOk 3
      ⟨1285, 1293, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_38 :
    m7bblo_10bba_odBoxOk 3
      ⟨1293, 1301, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_39 :
    m7bblo_10bba_odBoxOk 3
      ⟨1301, 1309, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_40 :
    m7bblo_10bba_odBoxOk 3
      ⟨1309, 1317, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od3_g0_41 :
    m7bblo_10bba_odBoxOk 3
      ⟨1317, 1325, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def m7bblo_10bba_od3_g0_boxes : List OddFastBox :=
  [⟨1109, 1117, 256, 44, 13, 1, true⟩, ⟨1117, 1125, 256, 44, 13, 1, true⟩,
   ⟨1125, 1133, 256, 44, 13, 1, true⟩, ⟨1133, 1141, 256, 44, 13, 1, true⟩,
   ⟨1141, 1149, 256, 44, 13, 1, true⟩, ⟨1149, 1157, 256, 44, 13, 1, true⟩,
   ⟨1157, 1161, 256, 44, 12, 1, false⟩, ⟨1161, 1165, 256, 44, 12, 1, false⟩,
   ⟨1165, 1169, 256, 44, 12, 1, false⟩, ⟨1169, 1173, 256, 44, 12, 1, false⟩,
   ⟨1173, 1177, 256, 44, 12, 1, false⟩, ⟨1177, 1181, 256, 44, 12, 1, false⟩,
   ⟨1181, 1185, 256, 44, 12, 1, false⟩, ⟨1185, 1189, 256, 44, 12, 1, false⟩,
   ⟨1189, 1193, 256, 44, 12, 1, false⟩, ⟨1193, 1197, 256, 44, 12, 1, false⟩,
   ⟨1197, 1201, 256, 44, 12, 1, false⟩, ⟨1201, 1205, 256, 44, 12, 1, false⟩,
   ⟨1205, 1209, 256, 44, 12, 1, false⟩, ⟨1209, 1213, 256, 44, 12, 1, false⟩,
   ⟨1213, 1217, 256, 44, 12, 1, false⟩, ⟨1217, 1221, 256, 44, 12, 1, false⟩,
   ⟨1221, 1225, 256, 44, 12, 1, false⟩, ⟨1225, 1229, 256, 44, 12, 1, false⟩,
   ⟨1229, 1233, 256, 44, 12, 1, false⟩, ⟨1233, 1237, 256, 44, 12, 1, false⟩,
   ⟨1237, 1241, 256, 44, 12, 1, false⟩, ⟨1241, 1245, 256, 44, 12, 1, false⟩,
   ⟨1245, 1249, 256, 44, 12, 1, false⟩, ⟨1249, 1253, 256, 44, 12, 1, false⟩,
   ⟨1253, 1257, 256, 44, 12, 1, false⟩, ⟨1257, 1261, 256, 44, 12, 1, false⟩,
   ⟨1261, 1265, 256, 44, 12, 1, false⟩, ⟨1265, 1269, 256, 44, 12, 1, false⟩,
   ⟨1269, 1273, 256, 44, 12, 1, false⟩, ⟨1273, 1277, 256, 44, 12, 1, false⟩,
   ⟨1277, 1285, 256, 44, 15, 1, false⟩, ⟨1285, 1293, 256, 43, 14, 1, false⟩,
   ⟨1293, 1301, 256, 43, 14, 1, false⟩, ⟨1301, 1309, 256, 43, 14, 1, false⟩,
   ⟨1309, 1317, 256, 43, 13, 1, false⟩, ⟨1317, 1325, 256, 43, 13, 1, false⟩]
private theorem m7bblo_10bba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 3 48 1 1325 256 1109 256 m7bblo_10bba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od3_g0_41 <|
  checkOddSegFast_nil (by decide)

private theorem m7bblo_10bba_od3_g0 :
    OnRect 8228 8240 21630 21645 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bblo_10bba_alpha 48 1 3
        1109 256 1325 256) :=
  m7bblo_10bba_gOddSeg 3 1109 256 (by decide) 1325 256 (by decide)
    m7bblo_10bba_od3_g0_boxes rfl m7bblo_10bba_od3_g0_ok

private theorem m7bblo_10bba_od4_g0_0 :
    m7bblo_10bba_odBoxOk 4
      ⟨3084, 3093, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od4_g0_1 :
    m7bblo_10bba_odBoxOk 4
      ⟨3093, 3102, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od4_g0_2 :
    m7bblo_10bba_odBoxOk 4
      ⟨6204, 6213, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od4_g0_3 :
    m7bblo_10bba_odBoxOk 4
      ⟨6213, 6222, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od4_g0_4 :
    m7bblo_10bba_odBoxOk 4
      ⟨6222, 6231, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od4_g0_5 :
    m7bblo_10bba_odBoxOk 4
      ⟨12462, 12471, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od4_g0_6 :
    m7bblo_10bba_odBoxOk 4
      ⟨12471, 12489, 2048, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od4_g0_7 :
    m7bblo_10bba_odBoxOk 4
      ⟨12489, 12507, 2048, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od4_g0_8 :
    m7bblo_10bba_odBoxOk 4
      ⟨12507, 12525, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od4_g0_9 :
    m7bblo_10bba_odBoxOk 4
      ⟨12525, 12543, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od4_g0_10 :
    m7bblo_10bba_odBoxOk 4
      ⟨12543, 12579, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od4_g0_11 :
    m7bblo_10bba_odBoxOk 4
      ⟨12579, 12624, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m7bblo_10bba_od4_g0_boxes : List OddFastBox :=
  [⟨3084, 3093, 512, 42, 12, 1, false⟩, ⟨3093, 3102, 512, 42, 15, 1, false⟩,
   ⟨6204, 6213, 1024, 42, 13, 1, false⟩, ⟨6213, 6222, 1024, 42, 14, 1, false⟩,
   ⟨6222, 6231, 1024, 42, 16, 1, false⟩, ⟨12462, 12471, 2048, 48, 14, 1, false⟩,
   ⟨12471, 12489, 2048, 42, 17, 1, false⟩, ⟨12489, 12507, 2048, 42, 15, 1, false⟩,
   ⟨12507, 12525, 2048, 42, 13, 1, false⟩, ⟨12525, 12543, 2048, 42, 13, 1, false⟩,
   ⟨12543, 12579, 2048, 42, 13, 1, false⟩, ⟨12579, 12624, 2048, 42, 13, 1, false⟩]
private theorem m7bblo_10bba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 4 48 1 12624 2048 3084 512 m7bblo_10bba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od4_g0_11 <|
  checkOddSegFast_nil (by decide)

private theorem m7bblo_10bba_od4_g0 :
    OnRect 8228 8240 21630 21645 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bblo_10bba_alpha 48 1 4
        3084 512 12624 2048) :=
  m7bblo_10bba_gOddSeg 4 3084 512 (by decide) 12624 2048 (by decide)
    m7bblo_10bba_od4_g0_boxes rfl m7bblo_10bba_od4_g0_ok

private theorem m7bblo_10bba_od5_g0_0 :
    m7bblo_10bba_odBoxOk 5
      ⟨3590, 3599, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_g0_1 :
    m7bblo_10bba_odBoxOk 5
      ⟨3599, 3608, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_g0_2 :
    m7bblo_10bba_odBoxOk 5
      ⟨3608, 3617, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_g0_3 :
    m7bblo_10bba_odBoxOk 5
      ⟨3617, 3626, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_g0_4 :
    m7bblo_10bba_odBoxOk 5
      ⟨3626, 3635, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_g0_5 :
    m7bblo_10bba_odBoxOk 5
      ⟨3635, 3644, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_g0_6 :
    m7bblo_10bba_odBoxOk 5
      ⟨3644, 3653, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od5_g0_7 :
    m7bblo_10bba_odBoxOk 5
      ⟨3653, 3662, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m7bblo_10bba_od5_g0_boxes : List OddFastBox :=
  [⟨3590, 3599, 512, 41, 12, 1, false⟩, ⟨3599, 3608, 512, 41, 12, 1, false⟩,
   ⟨3608, 3617, 512, 41, 12, 1, false⟩, ⟨3617, 3626, 512, 41, 12, 1, false⟩,
   ⟨3626, 3635, 512, 41, 12, 1, false⟩, ⟨3635, 3644, 512, 41, 12, 1, false⟩,
   ⟨3644, 3653, 512, 41, 12, 1, false⟩, ⟨3653, 3662, 512, 41, 12, 1, false⟩]
private theorem m7bblo_10bba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 5 48 1 3662 512 3590 512 m7bblo_10bba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_10bba_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m7bblo_10bba_od5_g0 :
    OnRect 8228 8240 21630 21645 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bblo_10bba_alpha 48 1 5
        3590 512 3662 512) :=
  m7bblo_10bba_gOddSeg 5 3590 512 (by decide) 3662 512 (by decide)
    m7bblo_10bba_od5_g0_boxes rfl m7bblo_10bba_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
