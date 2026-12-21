/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U02Core

/-!
# Tile-level gap boxes for `m9t01u_02` (windows the parent `pcp045` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t01u_02_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t01u_02_m11 m9t01u_02_m12 m9t01u_02_m22
      m9t01u_02_m11Col m9t01u_02_m12Col m9t01u_02_m22Col
      m9t01u_02_hsI m9t01u_02_hσI m9t01u_02_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2770 2771 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t01u_02_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t01u_02_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t01u_02_m11 m9t01u_02_m12 m9t01u_02_m22
    m9t01u_02_m11Col m9t01u_02_m12Col m9t01u_02_m22Col
    (by decide) (by decide) (by decide) m9t01u_02_mat_ok
    m9t01u_02_m11Col_ok m9t01u_02_m12Col_ok m9t01u_02_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t01u_02_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t01u_02_pPos m9t01u_02_pNeg
      m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2770 2771 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_02_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t01u_02_δ0I.Mem s35_scale
      (((2770 + 2771 - (1032 + 1034) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t01u_02_hδI.Mem s35_scale
      (((2771 - 2770 + (1034 - 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t01u_02_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t01u_02_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t01u_02_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t01u_02_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t01u_02_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t01u_02_psi_ok
    m9t01u_02_pPosCol_ok m9t01u_02_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t01u_02_od0_g0_0 :
    m9t01u_02_odBoxOk 0
      ⟨1775, 1780, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od0_g0_1 :
    m9t01u_02_odBoxOk 0
      ⟨1780, 1785, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od0_g0_2 :
    m9t01u_02_odBoxOk 0
      ⟨1785, 1790, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od0_g0_3 :
    m9t01u_02_odBoxOk 0
      ⟨1790, 1795, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t01u_02_od0_g0_boxes : List OddFastBox :=
  [⟨1775, 1780, 256, 42, 13, 1, false⟩, ⟨1780, 1785, 256, 42, 14, 1, false⟩,
   ⟨1785, 1790, 256, 42, 13, 1, false⟩, ⟨1790, 1795, 256, 42, 13, 1, false⟩]
private theorem m9t01u_02_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 0 48 1 1795 256 1775 256 m9t01u_02_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od0_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9t01u_02_od0_g0 :
    OnRect 1032 1034 2770 2771 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_02_alpha 48 1 0
        1775 256 1795 256) :=
  m9t01u_02_gOddSeg 0 1775 256 (by decide) 1795 256 (by decide)
    m9t01u_02_od0_g0_boxes rfl m9t01u_02_od0_g0_ok

private theorem m9t01u_02_od2_g0_0 :
    m9t01u_02_odBoxOk 2
      ⟨1957, 1965, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_1 :
    m9t01u_02_odBoxOk 2
      ⟨1965, 1973, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_2 :
    m9t01u_02_odBoxOk 2
      ⟨1973, 1981, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_3 :
    m9t01u_02_odBoxOk 2
      ⟨1981, 1989, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_4 :
    m9t01u_02_odBoxOk 2
      ⟨1989, 1997, 512, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_5 :
    m9t01u_02_odBoxOk 2
      ⟨1997, 2001, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_6 :
    m9t01u_02_odBoxOk 2
      ⟨2001, 2005, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_7 :
    m9t01u_02_odBoxOk 2
      ⟨2005, 2009, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_8 :
    m9t01u_02_odBoxOk 2
      ⟨2009, 2013, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_9 :
    m9t01u_02_odBoxOk 2
      ⟨2013, 2017, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_10 :
    m9t01u_02_odBoxOk 2
      ⟨2017, 2021, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_11 :
    m9t01u_02_odBoxOk 2
      ⟨2021, 2025, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_12 :
    m9t01u_02_odBoxOk 2
      ⟨2025, 2029, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_13 :
    m9t01u_02_odBoxOk 2
      ⟨2029, 2033, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_14 :
    m9t01u_02_odBoxOk 2
      ⟨2033, 2037, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_15 :
    m9t01u_02_odBoxOk 2
      ⟨2037, 2041, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_16 :
    m9t01u_02_odBoxOk 2
      ⟨2041, 2045, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_17 :
    m9t01u_02_odBoxOk 2
      ⟨2045, 2049, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_18 :
    m9t01u_02_odBoxOk 2
      ⟨2049, 2053, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_19 :
    m9t01u_02_odBoxOk 2
      ⟨2053, 2057, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_20 :
    m9t01u_02_odBoxOk 2
      ⟨2057, 2061, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_21 :
    m9t01u_02_odBoxOk 2
      ⟨2061, 2065, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_22 :
    m9t01u_02_odBoxOk 2
      ⟨2065, 2069, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_23 :
    m9t01u_02_odBoxOk 2
      ⟨2069, 2073, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_24 :
    m9t01u_02_odBoxOk 2
      ⟨2073, 2077, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_25 :
    m9t01u_02_odBoxOk 2
      ⟨2077, 2081, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_26 :
    m9t01u_02_odBoxOk 2
      ⟨2081, 2085, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_27 :
    m9t01u_02_odBoxOk 2
      ⟨2085, 2089, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_28 :
    m9t01u_02_odBoxOk 2
      ⟨2089, 2093, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_29 :
    m9t01u_02_odBoxOk 2
      ⟨2093, 2097, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_30 :
    m9t01u_02_odBoxOk 2
      ⟨2097, 2101, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_31 :
    m9t01u_02_odBoxOk 2
      ⟨2101, 2105, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_32 :
    m9t01u_02_odBoxOk 2
      ⟨2105, 2109, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_33 :
    m9t01u_02_odBoxOk 2
      ⟨2109, 2113, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_34 :
    m9t01u_02_odBoxOk 2
      ⟨2113, 2117, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_35 :
    m9t01u_02_odBoxOk 2
      ⟨2117, 2121, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_36 :
    m9t01u_02_odBoxOk 2
      ⟨2121, 2125, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_37 :
    m9t01u_02_odBoxOk 2
      ⟨2125, 2129, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_38 :
    m9t01u_02_odBoxOk 2
      ⟨2129, 2133, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_39 :
    m9t01u_02_odBoxOk 2
      ⟨2133, 2137, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_40 :
    m9t01u_02_odBoxOk 2
      ⟨2137, 2141, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_41 :
    m9t01u_02_odBoxOk 2
      ⟨2141, 2149, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_42 :
    m9t01u_02_odBoxOk 2
      ⟨2149, 2157, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_43 :
    m9t01u_02_odBoxOk 2
      ⟨2157, 2165, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_44 :
    m9t01u_02_odBoxOk 2
      ⟨2165, 2173, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_45 :
    m9t01u_02_odBoxOk 2
      ⟨2173, 2181, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_46 :
    m9t01u_02_odBoxOk 2
      ⟨2181, 2189, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_47 :
    m9t01u_02_odBoxOk 2
      ⟨2189, 2197, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_48 :
    m9t01u_02_odBoxOk 2
      ⟨2197, 2205, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_49 :
    m9t01u_02_odBoxOk 2
      ⟨2205, 2213, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_50 :
    m9t01u_02_odBoxOk 2
      ⟨2213, 2221, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_51 :
    m9t01u_02_odBoxOk 2
      ⟨2221, 2229, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_52 :
    m9t01u_02_odBoxOk 2
      ⟨2229, 2237, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_53 :
    m9t01u_02_odBoxOk 2
      ⟨2237, 2245, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_54 :
    m9t01u_02_odBoxOk 2
      ⟨2245, 2253, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_55 :
    m9t01u_02_odBoxOk 2
      ⟨2253, 2261, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_56 :
    m9t01u_02_odBoxOk 2
      ⟨2261, 2269, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_57 :
    m9t01u_02_odBoxOk 2
      ⟨2269, 2277, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_58 :
    m9t01u_02_odBoxOk 2
      ⟨2277, 2285, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_59 :
    m9t01u_02_odBoxOk 2
      ⟨2285, 2293, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_60 :
    m9t01u_02_odBoxOk 2
      ⟨2293, 2301, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_61 :
    m9t01u_02_odBoxOk 2
      ⟨2301, 2309, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_62 :
    m9t01u_02_odBoxOk 2
      ⟨2309, 2317, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_63 :
    m9t01u_02_odBoxOk 2
      ⟨2317, 2325, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_64 :
    m9t01u_02_odBoxOk 2
      ⟨2325, 2333, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_65 :
    m9t01u_02_odBoxOk 2
      ⟨2333, 2341, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_66 :
    m9t01u_02_odBoxOk 2
      ⟨2341, 2349, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_67 :
    m9t01u_02_odBoxOk 2
      ⟨2349, 2357, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_68 :
    m9t01u_02_odBoxOk 2
      ⟨2357, 2365, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_69 :
    m9t01u_02_odBoxOk 2
      ⟨2365, 2373, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_70 :
    m9t01u_02_odBoxOk 2
      ⟨2373, 2381, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_71 :
    m9t01u_02_odBoxOk 2
      ⟨2381, 2389, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_72 :
    m9t01u_02_odBoxOk 2
      ⟨2389, 2397, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_73 :
    m9t01u_02_odBoxOk 2
      ⟨2397, 2405, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_74 :
    m9t01u_02_odBoxOk 2
      ⟨2405, 2413, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_75 :
    m9t01u_02_odBoxOk 2
      ⟨2413, 2421, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_76 :
    m9t01u_02_odBoxOk 2
      ⟨2421, 2429, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_77 :
    m9t01u_02_odBoxOk 2
      ⟨2429, 2437, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_78 :
    m9t01u_02_odBoxOk 2
      ⟨2437, 2445, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_79 :
    m9t01u_02_odBoxOk 2
      ⟨2445, 2453, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_80 :
    m9t01u_02_odBoxOk 2
      ⟨2453, 2461, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_81 :
    m9t01u_02_odBoxOk 2
      ⟨2461, 2469, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_82 :
    m9t01u_02_odBoxOk 2
      ⟨2469, 2477, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_83 :
    m9t01u_02_odBoxOk 2
      ⟨2477, 2485, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_84 :
    m9t01u_02_odBoxOk 2
      ⟨2485, 2493, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_85 :
    m9t01u_02_odBoxOk 2
      ⟨2493, 2501, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_86 :
    m9t01u_02_odBoxOk 2
      ⟨2501, 2509, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_87 :
    m9t01u_02_odBoxOk 2
      ⟨2509, 2517, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_88 :
    m9t01u_02_odBoxOk 2
      ⟨2517, 2525, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_89 :
    m9t01u_02_odBoxOk 2
      ⟨2525, 2533, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_90 :
    m9t01u_02_odBoxOk 2
      ⟨2533, 2541, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_91 :
    m9t01u_02_odBoxOk 2
      ⟨2541, 2549, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_92 :
    m9t01u_02_odBoxOk 2
      ⟨2549, 2557, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_93 :
    m9t01u_02_odBoxOk 2
      ⟨2557, 2565, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_94 :
    m9t01u_02_odBoxOk 2
      ⟨2565, 2573, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_95 :
    m9t01u_02_odBoxOk 2
      ⟨2573, 2581, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_96 :
    m9t01u_02_odBoxOk 2
      ⟨2581, 2589, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_97 :
    m9t01u_02_odBoxOk 2
      ⟨2589, 2597, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_98 :
    m9t01u_02_odBoxOk 2
      ⟨2597, 2605, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_99 :
    m9t01u_02_odBoxOk 2
      ⟨2605, 2613, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_100 :
    m9t01u_02_odBoxOk 2
      ⟨2613, 2621, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_101 :
    m9t01u_02_odBoxOk 2
      ⟨2621, 2629, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_102 :
    m9t01u_02_odBoxOk 2
      ⟨2629, 2637, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_103 :
    m9t01u_02_odBoxOk 2
      ⟨2637, 2645, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_104 :
    m9t01u_02_odBoxOk 2
      ⟨2645, 2653, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_105 :
    m9t01u_02_odBoxOk 2
      ⟨2653, 2661, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_106 :
    m9t01u_02_odBoxOk 2
      ⟨2661, 2669, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_107 :
    m9t01u_02_odBoxOk 2
      ⟨2669, 2677, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_108 :
    m9t01u_02_odBoxOk 2
      ⟨2677, 2685, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_109 :
    m9t01u_02_odBoxOk 2
      ⟨2685, 2693, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_110 :
    m9t01u_02_odBoxOk 2
      ⟨2693, 2701, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_111 :
    m9t01u_02_odBoxOk 2
      ⟨2701, 2709, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_112 :
    m9t01u_02_odBoxOk 2
      ⟨2709, 2717, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_113 :
    m9t01u_02_odBoxOk 2
      ⟨2717, 2725, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_114 :
    m9t01u_02_odBoxOk 2
      ⟨2725, 2733, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_115 :
    m9t01u_02_odBoxOk 2
      ⟨2733, 2741, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_116 :
    m9t01u_02_odBoxOk 2
      ⟨2741, 2749, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_117 :
    m9t01u_02_odBoxOk 2
      ⟨2749, 2757, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_118 :
    m9t01u_02_odBoxOk 2
      ⟨2757, 2765, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_119 :
    m9t01u_02_odBoxOk 2
      ⟨2765, 2773, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_120 :
    m9t01u_02_odBoxOk 2
      ⟨2773, 2781, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od2_g0_121 :
    m9t01u_02_odBoxOk 2
      ⟨2781, 2789, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t01u_02_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨1957, 1965, 512, 45, 13, 1, false⟩, ⟨1965, 1973, 512, 45, 14, 1, false⟩,
   ⟨1973, 1981, 512, 45, 14, 1, false⟩, ⟨1981, 1989, 512, 45, 15, 1, false⟩,
   ⟨1989, 1997, 512, 45, 16, 1, false⟩, ⟨1997, 2001, 512, 45, 13, 1, false⟩,
   ⟨2001, 2005, 512, 45, 14, 1, false⟩, ⟨2005, 2009, 512, 45, 14, 1, false⟩,
   ⟨2009, 2013, 512, 45, 14, 1, false⟩, ⟨2013, 2017, 512, 45, 14, 1, false⟩,
   ⟨2017, 2021, 512, 45, 14, 1, false⟩, ⟨2021, 2025, 512, 45, 15, 1, false⟩,
   ⟨2025, 2029, 512, 45, 15, 1, false⟩, ⟨2029, 2033, 512, 45, 15, 1, false⟩,
   ⟨2033, 2037, 512, 45, 15, 1, false⟩, ⟨2037, 2041, 512, 45, 15, 1, false⟩,
   ⟨2041, 2045, 512, 45, 15, 1, false⟩, ⟨2045, 2049, 512, 45, 15, 1, false⟩,
   ⟨2049, 2053, 512, 44, 15, 1, false⟩, ⟨2053, 2057, 512, 44, 15, 1, false⟩,
   ⟨2057, 2061, 512, 44, 15, 1, false⟩, ⟨2061, 2065, 512, 44, 15, 1, false⟩,
   ⟨2065, 2069, 512, 44, 15, 1, false⟩, ⟨2069, 2073, 512, 44, 15, 1, false⟩,
   ⟨2073, 2077, 512, 44, 15, 1, false⟩, ⟨2077, 2081, 512, 44, 15, 1, false⟩,
   ⟨2081, 2085, 512, 44, 15, 1, false⟩, ⟨2085, 2089, 512, 44, 15, 1, false⟩,
   ⟨2089, 2093, 512, 44, 15, 1, false⟩, ⟨2093, 2097, 512, 44, 15, 1, false⟩,
   ⟨2097, 2101, 512, 44, 14, 1, false⟩, ⟨2101, 2105, 512, 44, 14, 1, false⟩,
   ⟨2105, 2109, 512, 44, 14, 1, false⟩, ⟨2109, 2113, 512, 44, 14, 1, false⟩,
   ⟨2113, 2117, 512, 44, 14, 1, false⟩, ⟨2117, 2121, 512, 44, 14, 1, false⟩,
   ⟨2121, 2125, 512, 44, 14, 1, false⟩, ⟨2125, 2129, 512, 44, 14, 1, false⟩,
   ⟨2129, 2133, 512, 44, 14, 1, false⟩, ⟨2133, 2137, 512, 44, 14, 1, false⟩,
   ⟨2137, 2141, 512, 44, 13, 1, false⟩, ⟨2141, 2149, 512, 44, 15, 1, false⟩,
   ⟨2149, 2157, 512, 44, 15, 1, false⟩, ⟨2157, 2165, 512, 44, 15, 1, false⟩,
   ⟨2165, 2173, 512, 44, 15, 1, false⟩, ⟨2173, 2181, 512, 44, 14, 1, false⟩,
   ⟨2181, 2189, 512, 44, 14, 1, false⟩, ⟨2189, 2197, 512, 44, 14, 1, false⟩,
   ⟨2197, 2205, 512, 44, 14, 1, false⟩, ⟨2205, 2213, 512, 44, 14, 1, false⟩,
   ⟨2213, 2221, 512, 44, 14, 1, false⟩, ⟨2221, 2229, 512, 44, 14, 1, false⟩,
   ⟨2229, 2237, 512, 44, 13, 1, false⟩, ⟨2237, 2245, 512, 44, 13, 1, false⟩,
   ⟨2245, 2253, 512, 44, 13, 1, false⟩, ⟨2253, 2261, 512, 44, 13, 1, false⟩,
   ⟨2261, 2269, 512, 44, 13, 1, false⟩, ⟨2269, 2277, 512, 44, 13, 1, false⟩,
   ⟨2277, 2285, 512, 44, 13, 1, false⟩, ⟨2285, 2293, 512, 44, 13, 1, false⟩]
private def m9t01u_02_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨2293, 2301, 512, 44, 13, 1, false⟩, ⟨2301, 2309, 512, 44, 13, 1, false⟩,
   ⟨2309, 2317, 512, 44, 13, 1, false⟩, ⟨2317, 2325, 512, 44, 13, 1, false⟩,
   ⟨2325, 2333, 512, 44, 13, 1, false⟩, ⟨2333, 2341, 512, 44, 13, 1, false⟩,
   ⟨2341, 2349, 512, 44, 13, 1, false⟩, ⟨2349, 2357, 512, 44, 13, 1, false⟩,
   ⟨2357, 2365, 512, 44, 13, 1, false⟩, ⟨2365, 2373, 512, 44, 13, 1, false⟩,
   ⟨2373, 2381, 512, 44, 13, 1, false⟩, ⟨2381, 2389, 512, 44, 13, 1, false⟩,
   ⟨2389, 2397, 512, 44, 13, 1, false⟩, ⟨2397, 2405, 512, 44, 13, 1, false⟩,
   ⟨2405, 2413, 512, 44, 13, 1, false⟩, ⟨2413, 2421, 512, 44, 13, 1, false⟩,
   ⟨2421, 2429, 512, 44, 13, 1, false⟩, ⟨2429, 2437, 512, 44, 13, 1, false⟩,
   ⟨2437, 2445, 512, 44, 13, 1, false⟩, ⟨2445, 2453, 512, 44, 13, 1, false⟩,
   ⟨2453, 2461, 512, 44, 13, 1, false⟩, ⟨2461, 2469, 512, 44, 13, 1, false⟩,
   ⟨2469, 2477, 512, 44, 13, 1, false⟩, ⟨2477, 2485, 512, 44, 13, 1, false⟩,
   ⟨2485, 2493, 512, 44, 13, 1, false⟩, ⟨2493, 2501, 512, 44, 13, 1, false⟩,
   ⟨2501, 2509, 512, 44, 13, 1, false⟩, ⟨2509, 2517, 512, 44, 13, 1, false⟩,
   ⟨2517, 2525, 512, 44, 13, 1, false⟩, ⟨2525, 2533, 512, 44, 13, 1, false⟩,
   ⟨2533, 2541, 512, 44, 13, 1, false⟩, ⟨2541, 2549, 512, 44, 13, 1, false⟩,
   ⟨2549, 2557, 512, 44, 13, 1, false⟩, ⟨2557, 2565, 512, 44, 13, 1, false⟩,
   ⟨2565, 2573, 512, 43, 13, 1, false⟩, ⟨2573, 2581, 512, 43, 13, 1, false⟩,
   ⟨2581, 2589, 512, 43, 13, 1, false⟩, ⟨2589, 2597, 512, 43, 13, 1, false⟩,
   ⟨2597, 2605, 512, 43, 13, 1, false⟩, ⟨2605, 2613, 512, 43, 13, 1, false⟩,
   ⟨2613, 2621, 512, 43, 13, 1, false⟩, ⟨2621, 2629, 512, 43, 13, 1, false⟩,
   ⟨2629, 2637, 512, 43, 13, 1, false⟩, ⟨2637, 2645, 512, 43, 13, 1, false⟩,
   ⟨2645, 2653, 512, 43, 13, 1, false⟩, ⟨2653, 2661, 512, 43, 13, 1, false⟩,
   ⟨2661, 2669, 512, 43, 13, 1, false⟩, ⟨2669, 2677, 512, 43, 13, 1, false⟩,
   ⟨2677, 2685, 512, 43, 13, 1, false⟩, ⟨2685, 2693, 512, 43, 13, 1, false⟩,
   ⟨2693, 2701, 512, 43, 13, 1, false⟩, ⟨2701, 2709, 512, 43, 13, 1, false⟩,
   ⟨2709, 2717, 512, 43, 13, 1, false⟩, ⟨2717, 2725, 512, 43, 13, 1, false⟩,
   ⟨2725, 2733, 512, 43, 13, 1, false⟩, ⟨2733, 2741, 512, 43, 13, 1, false⟩,
   ⟨2741, 2749, 512, 43, 13, 1, false⟩, ⟨2749, 2757, 512, 43, 13, 1, false⟩,
   ⟨2757, 2765, 512, 43, 13, 1, false⟩, ⟨2765, 2773, 512, 43, 13, 1, false⟩]
private def m9t01u_02_od2_g0_boxes_c2 : List OddFastBox :=
  [⟨2773, 2781, 512, 43, 12, 1, false⟩, ⟨2781, 2789, 512, 43, 12, 1, false⟩]
private def m9t01u_02_od2_g0_boxes : List OddFastBox :=
  m9t01u_02_od2_g0_boxes_c0 ++ m9t01u_02_od2_g0_boxes_c1 ++ m9t01u_02_od2_g0_boxes_c2
private theorem m9t01u_02_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 2 48 1 2789 512
      2293 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 2 48 1 2789 512
      1957 512 (m9t01u_02_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_59 <|
  hr
private theorem m9t01u_02_od2_g0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 2 48 1 2789 512
      2773 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 2 48 1 2789 512
      2293 512 (m9t01u_02_od2_g0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_116 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_117 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_118 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_119 <|
  hr
private theorem m9t01u_02_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 2 48 1 2789 512
      2773 512 m9t01u_02_od2_g0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_120 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od2_g0_121 <|
  checkOddSegFast_nil (by decide)
private theorem m9t01u_02_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 2 48 1 2789 512
      1957 512 m9t01u_02_od2_g0_boxes = true :=
  m9t01u_02_od2_g0_ok_s0 <|
  m9t01u_02_od2_g0_ok_s1 <|
  m9t01u_02_od2_g0_ok_last

private theorem m9t01u_02_od2_g0 :
    OnRect 1032 1034 2770 2771 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_02_alpha 48 1 2
        1957 512 2789 512) :=
  m9t01u_02_gOddSeg 2 1957 512 (by decide) 2789 512 (by decide)
    m9t01u_02_od2_g0_boxes rfl m9t01u_02_od2_g0_ok

private theorem m9t01u_02_od3_g0_0 :
    m9t01u_02_odBoxOk 3
      ⟨256, 257, 64, 44, 18, 1, true⟩ = true := by
  decide +kernel
private def m9t01u_02_od3_g0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 18, 1, true⟩]
private theorem m9t01u_02_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 3 48 1 257 64 256 64 m9t01u_02_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9t01u_02_od3_g0 :
    OnRect 1032 1034 2770 2771 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_02_alpha 48 1 3
        256 64 257 64) :=
  m9t01u_02_gOddSeg 3 256 64 (by decide) 257 64 (by decide)
    m9t01u_02_od3_g0_boxes rfl m9t01u_02_od3_g0_ok

private theorem m9t01u_02_od3_g1_0 :
    m9t01u_02_odBoxOk 3
      ⟨4553, 4566, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_1 :
    m9t01u_02_odBoxOk 3
      ⟨4566, 4579, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_2 :
    m9t01u_02_odBoxOk 3
      ⟨4579, 4592, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_3 :
    m9t01u_02_odBoxOk 3
      ⟨4592, 4605, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_4 :
    m9t01u_02_odBoxOk 3
      ⟨4605, 4618, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_5 :
    m9t01u_02_odBoxOk 3
      ⟨9236, 9249, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_6 :
    m9t01u_02_odBoxOk 3
      ⟨9249, 9262, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_7 :
    m9t01u_02_odBoxOk 3
      ⟨9262, 9275, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_8 :
    m9t01u_02_odBoxOk 3
      ⟨9275, 9288, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_9 :
    m9t01u_02_odBoxOk 3
      ⟨9288, 9301, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_10 :
    m9t01u_02_odBoxOk 3
      ⟨9301, 9314, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_11 :
    m9t01u_02_odBoxOk 3
      ⟨9314, 9327, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_12 :
    m9t01u_02_odBoxOk 3
      ⟨9327, 9340, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_13 :
    m9t01u_02_odBoxOk 3
      ⟨9340, 9353, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_14 :
    m9t01u_02_odBoxOk 3
      ⟨9353, 9366, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_15 :
    m9t01u_02_odBoxOk 3
      ⟨9366, 9379, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_16 :
    m9t01u_02_odBoxOk 3
      ⟨9379, 9392, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_17 :
    m9t01u_02_odBoxOk 3
      ⟨9392, 9405, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_18 :
    m9t01u_02_odBoxOk 3
      ⟨9405, 9418, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_19 :
    m9t01u_02_odBoxOk 3
      ⟨9418, 9431, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_20 :
    m9t01u_02_odBoxOk 3
      ⟨9431, 9444, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_21 :
    m9t01u_02_odBoxOk 3
      ⟨9444, 9457, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_22 :
    m9t01u_02_odBoxOk 3
      ⟨9457, 9470, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_23 :
    m9t01u_02_odBoxOk 3
      ⟨9470, 9483, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_24 :
    m9t01u_02_odBoxOk 3
      ⟨9483, 9496, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_25 :
    m9t01u_02_odBoxOk 3
      ⟨9496, 9509, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_26 :
    m9t01u_02_odBoxOk 3
      ⟨9509, 9522, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_27 :
    m9t01u_02_odBoxOk 3
      ⟨9522, 9535, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_28 :
    m9t01u_02_odBoxOk 3
      ⟨9535, 9548, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_29 :
    m9t01u_02_odBoxOk 3
      ⟨9548, 9561, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_30 :
    m9t01u_02_odBoxOk 3
      ⟨9561, 9574, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_31 :
    m9t01u_02_odBoxOk 3
      ⟨9574, 9587, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_32 :
    m9t01u_02_odBoxOk 3
      ⟨9587, 9600, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_33 :
    m9t01u_02_odBoxOk 3
      ⟨9600, 9613, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_34 :
    m9t01u_02_odBoxOk 3
      ⟨9613, 9626, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_35 :
    m9t01u_02_odBoxOk 3
      ⟨9626, 9639, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_36 :
    m9t01u_02_odBoxOk 3
      ⟨9639, 9665, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_37 :
    m9t01u_02_odBoxOk 3
      ⟨9665, 9691, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_38 :
    m9t01u_02_odBoxOk 3
      ⟨9691, 9717, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_39 :
    m9t01u_02_odBoxOk 3
      ⟨9717, 9743, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_40 :
    m9t01u_02_odBoxOk 3
      ⟨9743, 9769, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_41 :
    m9t01u_02_odBoxOk 3
      ⟨9769, 9795, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_42 :
    m9t01u_02_odBoxOk 3
      ⟨9795, 9821, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_43 :
    m9t01u_02_odBoxOk 3
      ⟨9821, 9847, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_44 :
    m9t01u_02_odBoxOk 3
      ⟨9847, 9873, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_45 :
    m9t01u_02_odBoxOk 3
      ⟨9873, 9899, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g1_46 :
    m9t01u_02_odBoxOk 3
      ⟨9899, 9938, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private def m9t01u_02_od3_g1_boxes : List OddFastBox :=
  [⟨4553, 4566, 1024, 44, 13, 1, true⟩, ⟨4566, 4579, 1024, 44, 14, 1, true⟩,
   ⟨4579, 4592, 1024, 44, 14, 1, true⟩, ⟨4592, 4605, 1024, 44, 14, 1, true⟩,
   ⟨4605, 4618, 1024, 44, 14, 1, true⟩, ⟨9236, 9249, 2048, 50, 14, 1, false⟩,
   ⟨9249, 9262, 2048, 50, 14, 1, false⟩, ⟨9262, 9275, 2048, 50, 14, 1, false⟩,
   ⟨9275, 9288, 2048, 50, 14, 1, false⟩, ⟨9288, 9301, 2048, 50, 14, 1, false⟩,
   ⟨9301, 9314, 2048, 50, 14, 1, false⟩, ⟨9314, 9327, 2048, 50, 14, 1, false⟩,
   ⟨9327, 9340, 2048, 50, 14, 1, false⟩, ⟨9340, 9353, 2048, 50, 14, 1, false⟩,
   ⟨9353, 9366, 2048, 50, 15, 1, false⟩, ⟨9366, 9379, 2048, 50, 15, 1, false⟩,
   ⟨9379, 9392, 2048, 50, 15, 1, false⟩, ⟨9392, 9405, 2048, 50, 15, 1, false⟩,
   ⟨9405, 9418, 2048, 50, 15, 1, false⟩, ⟨9418, 9431, 2048, 50, 15, 1, false⟩,
   ⟨9431, 9444, 2048, 50, 15, 1, false⟩, ⟨9444, 9457, 2048, 50, 15, 1, false⟩,
   ⟨9457, 9470, 2048, 50, 15, 1, false⟩, ⟨9470, 9483, 2048, 50, 15, 1, false⟩,
   ⟨9483, 9496, 2048, 50, 15, 1, false⟩, ⟨9496, 9509, 2048, 50, 14, 1, false⟩,
   ⟨9509, 9522, 2048, 50, 14, 1, false⟩, ⟨9522, 9535, 2048, 50, 14, 1, false⟩,
   ⟨9535, 9548, 2048, 50, 14, 1, false⟩, ⟨9548, 9561, 2048, 50, 14, 1, false⟩,
   ⟨9561, 9574, 2048, 50, 14, 1, false⟩, ⟨9574, 9587, 2048, 50, 14, 1, false⟩,
   ⟨9587, 9600, 2048, 50, 14, 1, false⟩, ⟨9600, 9613, 2048, 50, 14, 1, false⟩,
   ⟨9613, 9626, 2048, 50, 14, 1, false⟩, ⟨9626, 9639, 2048, 50, 14, 1, false⟩,
   ⟨9639, 9665, 2048, 44, 16, 1, false⟩, ⟨9665, 9691, 2048, 44, 15, 1, false⟩,
   ⟨9691, 9717, 2048, 44, 14, 1, false⟩, ⟨9717, 9743, 2048, 44, 14, 1, false⟩,
   ⟨9743, 9769, 2048, 44, 14, 1, false⟩, ⟨9769, 9795, 2048, 44, 14, 1, false⟩,
   ⟨9795, 9821, 2048, 44, 14, 1, false⟩, ⟨9821, 9847, 2048, 44, 14, 1, false⟩,
   ⟨9847, 9873, 2048, 44, 13, 1, false⟩, ⟨9873, 9899, 2048, 44, 13, 1, false⟩,
   ⟨9899, 9938, 2048, 44, 16, 1, false⟩]
private theorem m9t01u_02_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 3 48 1 9938 2048 4553 1024 m9t01u_02_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g1_46 <|
  checkOddSegFast_nil (by decide)

private theorem m9t01u_02_od3_g1 :
    OnRect 1032 1034 2770 2771 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_02_alpha 48 1 3
        4553 1024 9938 2048) :=
  m9t01u_02_gOddSeg 3 4553 1024 (by decide) 9938 2048 (by decide)
    m9t01u_02_od3_g1_boxes rfl m9t01u_02_od3_g1_ok

private theorem m9t01u_02_od3_g2_0 :
    m9t01u_02_odBoxOk 3
      ⟨5306, 5327, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_1 :
    m9t01u_02_odBoxOk 3
      ⟨10654, 10675, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_2 :
    m9t01u_02_odBoxOk 3
      ⟨10675, 10696, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_3 :
    m9t01u_02_odBoxOk 3
      ⟨10696, 10717, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_4 :
    m9t01u_02_odBoxOk 3
      ⟨10717, 10738, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_5 :
    m9t01u_02_odBoxOk 3
      ⟨10738, 10759, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_6 :
    m9t01u_02_odBoxOk 3
      ⟨10759, 10780, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_7 :
    m9t01u_02_odBoxOk 3
      ⟨10780, 10801, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_8 :
    m9t01u_02_odBoxOk 3
      ⟨10801, 10822, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_9 :
    m9t01u_02_odBoxOk 3
      ⟨10822, 10843, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_10 :
    m9t01u_02_odBoxOk 3
      ⟨10843, 10864, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_11 :
    m9t01u_02_odBoxOk 3
      ⟨10864, 10885, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_12 :
    m9t01u_02_odBoxOk 3
      ⟨10885, 10906, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_13 :
    m9t01u_02_odBoxOk 3
      ⟨10906, 10927, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_14 :
    m9t01u_02_odBoxOk 3
      ⟨10927, 10948, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_15 :
    m9t01u_02_odBoxOk 3
      ⟨10948, 10969, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_16 :
    m9t01u_02_odBoxOk 3
      ⟨10969, 10990, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_17 :
    m9t01u_02_odBoxOk 3
      ⟨10990, 11011, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_18 :
    m9t01u_02_odBoxOk 3
      ⟨11011, 11032, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_19 :
    m9t01u_02_odBoxOk 3
      ⟨11032, 11053, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_20 :
    m9t01u_02_odBoxOk 3
      ⟨11053, 11074, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_21 :
    m9t01u_02_odBoxOk 3
      ⟨11074, 11095, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_22 :
    m9t01u_02_odBoxOk 3
      ⟨11095, 11116, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_23 :
    m9t01u_02_odBoxOk 3
      ⟨11116, 11137, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_24 :
    m9t01u_02_odBoxOk 3
      ⟨11137, 11158, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_25 :
    m9t01u_02_odBoxOk 3
      ⟨11158, 11179, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_26 :
    m9t01u_02_odBoxOk 3
      ⟨11179, 11200, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_27 :
    m9t01u_02_odBoxOk 3
      ⟨11200, 11221, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_28 :
    m9t01u_02_odBoxOk 3
      ⟨11221, 11263, 2048, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od3_g2_29 :
    m9t01u_02_odBoxOk 3
      ⟨11263, 11284, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t01u_02_od3_g2_boxes : List OddFastBox :=
  [⟨5306, 5327, 1024, 43, 15, 1, false⟩, ⟨10654, 10675, 2048, 43, 12, 1, false⟩,
   ⟨10675, 10696, 2048, 43, 12, 1, false⟩, ⟨10696, 10717, 2048, 43, 13, 1, false⟩,
   ⟨10717, 10738, 2048, 43, 13, 1, false⟩, ⟨10738, 10759, 2048, 43, 13, 1, false⟩,
   ⟨10759, 10780, 2048, 43, 13, 1, false⟩, ⟨10780, 10801, 2048, 43, 13, 1, false⟩,
   ⟨10801, 10822, 2048, 43, 13, 1, false⟩, ⟨10822, 10843, 2048, 43, 13, 1, false⟩,
   ⟨10843, 10864, 2048, 43, 13, 1, false⟩, ⟨10864, 10885, 2048, 43, 13, 1, false⟩,
   ⟨10885, 10906, 2048, 43, 13, 1, false⟩, ⟨10906, 10927, 2048, 43, 13, 1, false⟩,
   ⟨10927, 10948, 2048, 43, 13, 1, false⟩, ⟨10948, 10969, 2048, 43, 13, 1, false⟩,
   ⟨10969, 10990, 2048, 43, 13, 1, false⟩, ⟨10990, 11011, 2048, 43, 13, 1, false⟩,
   ⟨11011, 11032, 2048, 43, 13, 1, false⟩, ⟨11032, 11053, 2048, 43, 13, 1, false⟩,
   ⟨11053, 11074, 2048, 43, 13, 1, false⟩, ⟨11074, 11095, 2048, 43, 13, 1, false⟩,
   ⟨11095, 11116, 2048, 43, 13, 1, false⟩, ⟨11116, 11137, 2048, 43, 13, 1, false⟩,
   ⟨11137, 11158, 2048, 43, 13, 1, false⟩, ⟨11158, 11179, 2048, 43, 13, 1, false⟩,
   ⟨11179, 11200, 2048, 43, 13, 1, false⟩, ⟨11200, 11221, 2048, 43, 12, 1, false⟩,
   ⟨11221, 11263, 2048, 43, 15, 1, false⟩, ⟨11263, 11284, 2048, 43, 12, 1, false⟩]
private theorem m9t01u_02_od3_g2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 3 48 1 11284 2048 5306 1024 m9t01u_02_od3_g2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od3_g2_29 <|
  checkOddSegFast_nil (by decide)

private theorem m9t01u_02_od3_g2 :
    OnRect 1032 1034 2770 2771 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_02_alpha 48 1 3
        5306 1024 11284 2048) :=
  m9t01u_02_gOddSeg 3 5306 1024 (by decide) 11284 2048 (by decide)
    m9t01u_02_od3_g2_boxes rfl m9t01u_02_od3_g2_ok

private theorem m9t01u_02_od4_g0_0 :
    m9t01u_02_odBoxOk 4
      ⟨6225, 6235, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od4_g0_1 :
    m9t01u_02_odBoxOk 4
      ⟨6235, 6245, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od4_g0_2 :
    m9t01u_02_odBoxOk 4
      ⟨6245, 6255, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od4_g0_3 :
    m9t01u_02_odBoxOk 4
      ⟨6255, 6260, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od4_g0_4 :
    m9t01u_02_odBoxOk 4
      ⟨6260, 6265, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od4_g0_5 :
    m9t01u_02_odBoxOk 4
      ⟨6265, 6270, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od4_g0_6 :
    m9t01u_02_odBoxOk 4
      ⟨6270, 6275, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od4_g0_7 :
    m9t01u_02_odBoxOk 4
      ⟨6275, 6285, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od4_g0_8 :
    m9t01u_02_odBoxOk 4
      ⟨6285, 6295, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od4_g0_9 :
    m9t01u_02_odBoxOk 4
      ⟨6295, 6305, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t01u_02_od4_g0_boxes : List OddFastBox :=
  [⟨6225, 6235, 1024, 42, 13, 1, false⟩, ⟨6235, 6245, 1024, 42, 14, 1, false⟩,
   ⟨6245, 6255, 1024, 42, 16, 1, false⟩, ⟨6255, 6260, 1024, 48, 14, 1, false⟩,
   ⟨6260, 6265, 1024, 48, 15, 1, false⟩, ⟨6265, 6270, 1024, 48, 15, 1, false⟩,
   ⟨6270, 6275, 1024, 48, 14, 1, false⟩, ⟨6275, 6285, 1024, 42, 16, 1, false⟩,
   ⟨6285, 6295, 1024, 42, 14, 1, false⟩, ⟨6295, 6305, 1024, 42, 13, 1, false⟩]
private theorem m9t01u_02_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 4 48 1 6305 1024 6225 1024 m9t01u_02_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od4_g0_9 <|
  checkOddSegFast_nil (by decide)

private theorem m9t01u_02_od4_g0 :
    OnRect 1032 1034 2770 2771 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_02_alpha 48 1 4
        6225 1024 6305 1024) :=
  m9t01u_02_gOddSeg 4 6225 1024 (by decide) 6305 1024 (by decide)
    m9t01u_02_od4_g0_boxes rfl m9t01u_02_od4_g0_ok

private theorem m9t01u_02_od5_g0_0 :
    m9t01u_02_odBoxOk 5
      ⟨6531, 6541, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g0_1 :
    m9t01u_02_odBoxOk 5
      ⟨6541, 6551, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g0_2 :
    m9t01u_02_odBoxOk 5
      ⟨6551, 6561, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g0_3 :
    m9t01u_02_odBoxOk 5
      ⟨6561, 6571, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g0_4 :
    m9t01u_02_odBoxOk 5
      ⟨6571, 6581, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g0_5 :
    m9t01u_02_odBoxOk 5
      ⟨6581, 6591, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g0_6 :
    m9t01u_02_odBoxOk 5
      ⟨6591, 6601, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g0_7 :
    m9t01u_02_odBoxOk 5
      ⟨6601, 6611, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g0_8 :
    m9t01u_02_odBoxOk 5
      ⟨6611, 6621, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g0_9 :
    m9t01u_02_odBoxOk 5
      ⟨6621, 6631, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g0_10 :
    m9t01u_02_odBoxOk 5
      ⟨6631, 6641, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g0_11 :
    m9t01u_02_odBoxOk 5
      ⟨6641, 6651, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g0_12 :
    m9t01u_02_odBoxOk 5
      ⟨6651, 6671, 1024, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g0_13 :
    m9t01u_02_odBoxOk 5
      ⟨6671, 6681, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g0_14 :
    m9t01u_02_odBoxOk 5
      ⟨6681, 6691, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t01u_02_od5_g0_boxes : List OddFastBox :=
  [⟨6531, 6541, 1024, 42, 12, 1, true⟩, ⟨6541, 6551, 1024, 42, 13, 1, true⟩,
   ⟨6551, 6561, 1024, 42, 13, 1, true⟩, ⟨6561, 6571, 1024, 42, 13, 1, true⟩,
   ⟨6571, 6581, 1024, 42, 13, 1, true⟩, ⟨6581, 6591, 1024, 42, 13, 1, true⟩,
   ⟨6591, 6601, 1024, 42, 13, 1, true⟩, ⟨6601, 6611, 1024, 42, 13, 1, true⟩,
   ⟨6611, 6621, 1024, 42, 13, 1, true⟩, ⟨6621, 6631, 1024, 42, 13, 1, true⟩,
   ⟨6631, 6641, 1024, 42, 13, 1, true⟩, ⟨6641, 6651, 1024, 42, 12, 1, true⟩,
   ⟨6651, 6671, 1024, 42, 15, 1, true⟩, ⟨6671, 6681, 1024, 42, 12, 1, false⟩,
   ⟨6681, 6691, 1024, 42, 12, 1, false⟩]
private theorem m9t01u_02_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 5 48 1 6691 1024 6531 1024 m9t01u_02_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g0_14 <|
  checkOddSegFast_nil (by decide)

private theorem m9t01u_02_od5_g0 :
    OnRect 1032 1034 2770 2771 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_02_alpha 48 1 5
        6531 1024 6691 1024) :=
  m9t01u_02_gOddSeg 5 6531 1024 (by decide) 6691 1024 (by decide)
    m9t01u_02_od5_g0_boxes rfl m9t01u_02_od5_g0_ok

private theorem m9t01u_02_od5_g1_0 :
    m9t01u_02_odBoxOk 5
      ⟨6991, 7004, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_1 :
    m9t01u_02_odBoxOk 5
      ⟨7004, 7017, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_2 :
    m9t01u_02_odBoxOk 5
      ⟨7017, 7030, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_3 :
    m9t01u_02_odBoxOk 5
      ⟨14060, 14073, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_4 :
    m9t01u_02_odBoxOk 5
      ⟨14073, 14086, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_5 :
    m9t01u_02_odBoxOk 5
      ⟨14086, 14099, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_6 :
    m9t01u_02_odBoxOk 5
      ⟨14099, 14112, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_7 :
    m9t01u_02_odBoxOk 5
      ⟨14112, 14125, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_8 :
    m9t01u_02_odBoxOk 5
      ⟨14125, 14138, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_9 :
    m9t01u_02_odBoxOk 5
      ⟨14138, 14151, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_10 :
    m9t01u_02_odBoxOk 5
      ⟨14151, 14164, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_11 :
    m9t01u_02_odBoxOk 5
      ⟨14164, 14177, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_12 :
    m9t01u_02_odBoxOk 5
      ⟨28354, 28367, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_13 :
    m9t01u_02_odBoxOk 5
      ⟨28367, 28380, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_14 :
    m9t01u_02_odBoxOk 5
      ⟨28380, 28393, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_15 :
    m9t01u_02_odBoxOk 5
      ⟨28393, 28406, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_16 :
    m9t01u_02_odBoxOk 5
      ⟨28406, 28419, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_17 :
    m9t01u_02_odBoxOk 5
      ⟨28419, 28432, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_18 :
    m9t01u_02_odBoxOk 5
      ⟨28432, 28445, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_19 :
    m9t01u_02_odBoxOk 5
      ⟨28445, 28458, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_20 :
    m9t01u_02_odBoxOk 5
      ⟨28458, 28471, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_21 :
    m9t01u_02_odBoxOk 5
      ⟨28471, 28484, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_22 :
    m9t01u_02_odBoxOk 5
      ⟨28484, 28497, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_23 :
    m9t01u_02_odBoxOk 5
      ⟨28497, 28523, 4096, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_24 :
    m9t01u_02_odBoxOk 5
      ⟨28523, 28549, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_25 :
    m9t01u_02_odBoxOk 5
      ⟨28549, 28575, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_26 :
    m9t01u_02_odBoxOk 5
      ⟨28575, 28601, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_27 :
    m9t01u_02_odBoxOk 5
      ⟨28601, 28627, 4096, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_28 :
    m9t01u_02_odBoxOk 5
      ⟨28627, 28653, 4096, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_29 :
    m9t01u_02_odBoxOk 5
      ⟨28653, 28705, 4096, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_30 :
    m9t01u_02_odBoxOk 5
      ⟨57410, 57501, 8192, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_g1_31 :
    m9t01u_02_odBoxOk 5
      ⟨57501, 57592, 8192, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t01u_02_od5_g1_boxes : List OddFastBox :=
  [⟨6991, 7004, 1024, 42, 13, 1, false⟩, ⟨7004, 7017, 1024, 42, 14, 1, false⟩,
   ⟨7017, 7030, 1024, 42, 14, 1, false⟩, ⟨14060, 14073, 2048, 48, 13, 1, false⟩,
   ⟨14073, 14086, 2048, 48, 13, 1, false⟩, ⟨14086, 14099, 2048, 48, 13, 1, false⟩,
   ⟨14099, 14112, 2048, 48, 13, 1, false⟩, ⟨14112, 14125, 2048, 48, 14, 1, false⟩,
   ⟨14125, 14138, 2048, 48, 14, 1, false⟩, ⟨14138, 14151, 2048, 48, 14, 1, false⟩,
   ⟨14151, 14164, 2048, 48, 15, 1, false⟩, ⟨14164, 14177, 2048, 48, 16, 1, false⟩,
   ⟨28354, 28367, 4096, 48, 14, 1, false⟩, ⟨28367, 28380, 4096, 48, 14, 1, false⟩,
   ⟨28380, 28393, 4096, 48, 14, 1, false⟩, ⟨28393, 28406, 4096, 48, 15, 1, false⟩,
   ⟨28406, 28419, 4096, 48, 15, 1, false⟩, ⟨28419, 28432, 4096, 48, 15, 1, false⟩,
   ⟨28432, 28445, 4096, 48, 15, 1, false⟩, ⟨28445, 28458, 4096, 48, 15, 1, false⟩,
   ⟨28458, 28471, 4096, 48, 15, 1, false⟩, ⟨28471, 28484, 4096, 48, 14, 1, false⟩,
   ⟨28484, 28497, 4096, 48, 14, 1, false⟩, ⟨28497, 28523, 4096, 48, 16, 1, false⟩,
   ⟨28523, 28549, 4096, 48, 15, 1, false⟩, ⟨28549, 28575, 4096, 48, 14, 1, false⟩,
   ⟨28575, 28601, 4096, 48, 14, 1, false⟩, ⟨28601, 28627, 4096, 48, 13, 1, false⟩,
   ⟨28627, 28653, 4096, 48, 13, 1, false⟩, ⟨28653, 28705, 4096, 42, 15, 1, false⟩,
   ⟨57410, 57501, 8192, 41, 13, 1, false⟩, ⟨57501, 57592, 8192, 41, 12, 1, false⟩]
private theorem m9t01u_02_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 5 48 1 57592 8192 6991 1024 m9t01u_02_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od5_g1_31 <|
  checkOddSegFast_nil (by decide)

private theorem m9t01u_02_od5_g1 :
    OnRect 1032 1034 2770 2771 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_02_alpha 48 1 5
        6991 1024 57592 8192) :=
  m9t01u_02_gOddSeg 5 6991 1024 (by decide) 57592 8192 (by decide)
    m9t01u_02_od5_g1_boxes rfl m9t01u_02_od5_g1_ok

private theorem m9t01u_02_od6_g0_0 :
    m9t01u_02_odBoxOk 6
      ⟨1999, 2002, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od6_g0_1 :
    m9t01u_02_odBoxOk 6
      ⟨2002, 2005, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od6_g0_2 :
    m9t01u_02_odBoxOk 6
      ⟨2005, 2008, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od6_g0_3 :
    m9t01u_02_odBoxOk 6
      ⟨2008, 2011, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t01u_02_od6_g0_boxes : List OddFastBox :=
  [⟨1999, 2002, 256, 41, 13, 1, false⟩, ⟨2002, 2005, 256, 41, 13, 1, false⟩,
   ⟨2005, 2008, 256, 41, 13, 1, false⟩, ⟨2008, 2011, 256, 41, 12, 1, false⟩]
private theorem m9t01u_02_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 6 48 1 2011 256 1999 256 m9t01u_02_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9t01u_02_od6_g0 :
    OnRect 1032 1034 2770 2771 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_02_alpha 48 1 6
        1999 256 2011 256) :=
  m9t01u_02_gOddSeg 6 1999 256 (by decide) 2011 256 (by decide)
    m9t01u_02_od6_g0_boxes rfl m9t01u_02_od6_g0_ok

private theorem m9t01u_02_od8_g0_0 :
    m9t01u_02_odBoxOk 8
      ⟨2599, 2605, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od8_g0_1 :
    m9t01u_02_odBoxOk 8
      ⟨2605, 2611, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private def m9t01u_02_od8_g0_boxes : List OddFastBox :=
  [⟨2599, 2605, 256, 38, 11, 1, false⟩, ⟨2605, 2611, 256, 38, 11, 1, false⟩]
private theorem m9t01u_02_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 8 48 1 2611 256 2599 256 m9t01u_02_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_02_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t01u_02_od8_g0 :
    OnRect 1032 1034 2770 2771 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_02_alpha 48 1 8
        2599 256 2611 256) :=
  m9t01u_02_gOddSeg 8 2599 256 (by decide) 2611 256 (by decide)
    m9t01u_02_od8_g0_boxes rfl m9t01u_02_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
