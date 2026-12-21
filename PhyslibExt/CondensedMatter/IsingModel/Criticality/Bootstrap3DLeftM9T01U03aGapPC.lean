/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03aCore

/-!
# Tile-level gap boxes for `m9t01u_03a` (windows the parent `pcp045` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t01u_03a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t01u_03a_m11 m9t01u_03a_m12 m9t01u_03a_m22
      m9t01u_03a_m11Col m9t01u_03a_m12Col m9t01u_03a_m22Col
      m9t01u_03a_hsI m9t01u_03a_hσI m9t01u_03a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1033 2771 2772 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t01u_03a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t01u_03a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t01u_03a_m11 m9t01u_03a_m12 m9t01u_03a_m22
    m9t01u_03a_m11Col m9t01u_03a_m12Col m9t01u_03a_m22Col
    (by decide) (by decide) (by decide) m9t01u_03a_mat_ok
    m9t01u_03a_m11Col_ok m9t01u_03a_m12Col_ok m9t01u_03a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t01u_03a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t01u_03a_pPos m9t01u_03a_pNeg
      m9t01u_03a_pPosCol m9t01u_03a_pNegCol
      1032 1033 2771 2772 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1033 2771 2772 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_03a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t01u_03a_δ0I.Mem s35_scale
      (((2771 + 2772 - (1032 + 1033) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t01u_03a_hδI.Mem s35_scale
      (((2772 - 2771 + (1033 - 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t01u_03a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t01u_03a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t01u_03a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t01u_03a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t01u_03a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t01u_03a_psi_ok
    m9t01u_03a_pPosCol_ok m9t01u_03a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t01u_03a_od0_g0_0 :
    m9t01u_03a_odBoxOk 0
      ⟨1775, 1780, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od0_g0_1 :
    m9t01u_03a_odBoxOk 0
      ⟨1780, 1785, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od0_g0_2 :
    m9t01u_03a_odBoxOk 0
      ⟨1785, 1790, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od0_g0_3 :
    m9t01u_03a_odBoxOk 0
      ⟨1790, 1795, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t01u_03a_od0_g0_boxes : List OddFastBox :=
  [⟨1775, 1780, 256, 42, 12, 1, false⟩, ⟨1780, 1785, 256, 42, 12, 1, false⟩,
   ⟨1785, 1790, 256, 42, 12, 1, false⟩, ⟨1790, 1795, 256, 42, 12, 1, false⟩]
private theorem m9t01u_03a_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_pPos m9t01u_03a_pNeg m9t01u_03a_pPosCol m9t01u_03a_pNegCol
      1032 1033 2771 2772 2000 0 48 1 1795 256 1775 256 m9t01u_03a_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od0_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9t01u_03a_od0_g0 :
    OnRect 1032 1033 2771 2772 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_03a_alpha 48 1 0
        1775 256 1795 256) :=
  m9t01u_03a_gOddSeg 0 1775 256 (by decide) 1795 256 (by decide)
    m9t01u_03a_od0_g0_boxes rfl m9t01u_03a_od0_g0_ok

private theorem m9t01u_03a_od2_g0_0 :
    m9t01u_03a_odBoxOk 2
      ⟨1957, 1965, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_1 :
    m9t01u_03a_odBoxOk 2
      ⟨1965, 1973, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_2 :
    m9t01u_03a_odBoxOk 2
      ⟨1973, 1981, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_3 :
    m9t01u_03a_odBoxOk 2
      ⟨1981, 1989, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_4 :
    m9t01u_03a_odBoxOk 2
      ⟨1989, 1997, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_5 :
    m9t01u_03a_odBoxOk 2
      ⟨1997, 2005, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_6 :
    m9t01u_03a_odBoxOk 2
      ⟨2005, 2013, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_7 :
    m9t01u_03a_odBoxOk 2
      ⟨2013, 2021, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_8 :
    m9t01u_03a_odBoxOk 2
      ⟨2021, 2029, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_9 :
    m9t01u_03a_odBoxOk 2
      ⟨2029, 2037, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_10 :
    m9t01u_03a_odBoxOk 2
      ⟨2037, 2045, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_11 :
    m9t01u_03a_odBoxOk 2
      ⟨2045, 2053, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_12 :
    m9t01u_03a_odBoxOk 2
      ⟨2053, 2061, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_13 :
    m9t01u_03a_odBoxOk 2
      ⟨2061, 2069, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_14 :
    m9t01u_03a_odBoxOk 2
      ⟨2069, 2077, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_15 :
    m9t01u_03a_odBoxOk 2
      ⟨2077, 2085, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_16 :
    m9t01u_03a_odBoxOk 2
      ⟨2085, 2093, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_17 :
    m9t01u_03a_odBoxOk 2
      ⟨2093, 2101, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_18 :
    m9t01u_03a_odBoxOk 2
      ⟨2101, 2109, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_19 :
    m9t01u_03a_odBoxOk 2
      ⟨2109, 2117, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_20 :
    m9t01u_03a_odBoxOk 2
      ⟨2117, 2125, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_21 :
    m9t01u_03a_odBoxOk 2
      ⟨2125, 2133, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_22 :
    m9t01u_03a_odBoxOk 2
      ⟨2133, 2141, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_23 :
    m9t01u_03a_odBoxOk 2
      ⟨2141, 2149, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_24 :
    m9t01u_03a_odBoxOk 2
      ⟨2149, 2157, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_25 :
    m9t01u_03a_odBoxOk 2
      ⟨2157, 2165, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_26 :
    m9t01u_03a_odBoxOk 2
      ⟨2165, 2173, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_27 :
    m9t01u_03a_odBoxOk 2
      ⟨2173, 2181, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_28 :
    m9t01u_03a_odBoxOk 2
      ⟨2181, 2189, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_29 :
    m9t01u_03a_odBoxOk 2
      ⟨2189, 2197, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_30 :
    m9t01u_03a_odBoxOk 2
      ⟨2197, 2205, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_31 :
    m9t01u_03a_odBoxOk 2
      ⟨2205, 2213, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_32 :
    m9t01u_03a_odBoxOk 2
      ⟨2213, 2221, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_33 :
    m9t01u_03a_odBoxOk 2
      ⟨2221, 2229, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_34 :
    m9t01u_03a_odBoxOk 2
      ⟨2229, 2237, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_35 :
    m9t01u_03a_odBoxOk 2
      ⟨2237, 2245, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_36 :
    m9t01u_03a_odBoxOk 2
      ⟨2245, 2253, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_37 :
    m9t01u_03a_odBoxOk 2
      ⟨2253, 2261, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_38 :
    m9t01u_03a_odBoxOk 2
      ⟨2261, 2269, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_39 :
    m9t01u_03a_odBoxOk 2
      ⟨2269, 2277, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_40 :
    m9t01u_03a_odBoxOk 2
      ⟨2277, 2285, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_41 :
    m9t01u_03a_odBoxOk 2
      ⟨2285, 2293, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_42 :
    m9t01u_03a_odBoxOk 2
      ⟨2293, 2301, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_43 :
    m9t01u_03a_odBoxOk 2
      ⟨2301, 2309, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_44 :
    m9t01u_03a_odBoxOk 2
      ⟨2309, 2317, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_45 :
    m9t01u_03a_odBoxOk 2
      ⟨2317, 2325, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_46 :
    m9t01u_03a_odBoxOk 2
      ⟨2325, 2333, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_47 :
    m9t01u_03a_odBoxOk 2
      ⟨2333, 2341, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_48 :
    m9t01u_03a_odBoxOk 2
      ⟨2341, 2349, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_49 :
    m9t01u_03a_odBoxOk 2
      ⟨2349, 2357, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_50 :
    m9t01u_03a_odBoxOk 2
      ⟨2357, 2365, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_51 :
    m9t01u_03a_odBoxOk 2
      ⟨2365, 2373, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_52 :
    m9t01u_03a_odBoxOk 2
      ⟨2373, 2381, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_53 :
    m9t01u_03a_odBoxOk 2
      ⟨2381, 2389, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_54 :
    m9t01u_03a_odBoxOk 2
      ⟨2389, 2397, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_55 :
    m9t01u_03a_odBoxOk 2
      ⟨2397, 2405, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_56 :
    m9t01u_03a_odBoxOk 2
      ⟨2405, 2413, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_57 :
    m9t01u_03a_odBoxOk 2
      ⟨2413, 2421, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_58 :
    m9t01u_03a_odBoxOk 2
      ⟨2421, 2429, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_59 :
    m9t01u_03a_odBoxOk 2
      ⟨2429, 2437, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_60 :
    m9t01u_03a_odBoxOk 2
      ⟨2437, 2445, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_61 :
    m9t01u_03a_odBoxOk 2
      ⟨2445, 2453, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_62 :
    m9t01u_03a_odBoxOk 2
      ⟨2453, 2461, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_63 :
    m9t01u_03a_odBoxOk 2
      ⟨2461, 2469, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_64 :
    m9t01u_03a_odBoxOk 2
      ⟨2469, 2477, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_65 :
    m9t01u_03a_odBoxOk 2
      ⟨2477, 2485, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_66 :
    m9t01u_03a_odBoxOk 2
      ⟨2485, 2493, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_67 :
    m9t01u_03a_odBoxOk 2
      ⟨2493, 2501, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_68 :
    m9t01u_03a_odBoxOk 2
      ⟨2501, 2509, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_69 :
    m9t01u_03a_odBoxOk 2
      ⟨2509, 2517, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_70 :
    m9t01u_03a_odBoxOk 2
      ⟨2517, 2525, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_71 :
    m9t01u_03a_odBoxOk 2
      ⟨2525, 2533, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_72 :
    m9t01u_03a_odBoxOk 2
      ⟨2533, 2541, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_73 :
    m9t01u_03a_odBoxOk 2
      ⟨2541, 2549, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_74 :
    m9t01u_03a_odBoxOk 2
      ⟨2549, 2557, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_75 :
    m9t01u_03a_odBoxOk 2
      ⟨2557, 2565, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_76 :
    m9t01u_03a_odBoxOk 2
      ⟨2565, 2573, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_77 :
    m9t01u_03a_odBoxOk 2
      ⟨2573, 2581, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_78 :
    m9t01u_03a_odBoxOk 2
      ⟨2581, 2589, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_79 :
    m9t01u_03a_odBoxOk 2
      ⟨2589, 2597, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_80 :
    m9t01u_03a_odBoxOk 2
      ⟨2597, 2605, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_81 :
    m9t01u_03a_odBoxOk 2
      ⟨2605, 2613, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_82 :
    m9t01u_03a_odBoxOk 2
      ⟨2613, 2621, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_83 :
    m9t01u_03a_odBoxOk 2
      ⟨2621, 2629, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_84 :
    m9t01u_03a_odBoxOk 2
      ⟨2629, 2637, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_85 :
    m9t01u_03a_odBoxOk 2
      ⟨2637, 2645, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_86 :
    m9t01u_03a_odBoxOk 2
      ⟨2645, 2653, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_87 :
    m9t01u_03a_odBoxOk 2
      ⟨2653, 2661, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_88 :
    m9t01u_03a_odBoxOk 2
      ⟨2661, 2669, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_89 :
    m9t01u_03a_odBoxOk 2
      ⟨2669, 2677, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_90 :
    m9t01u_03a_odBoxOk 2
      ⟨2677, 2685, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_91 :
    m9t01u_03a_odBoxOk 2
      ⟨2685, 2693, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_92 :
    m9t01u_03a_odBoxOk 2
      ⟨2693, 2701, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_93 :
    m9t01u_03a_odBoxOk 2
      ⟨2701, 2709, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_94 :
    m9t01u_03a_odBoxOk 2
      ⟨2709, 2717, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_95 :
    m9t01u_03a_odBoxOk 2
      ⟨2717, 2725, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_96 :
    m9t01u_03a_odBoxOk 2
      ⟨2725, 2733, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_97 :
    m9t01u_03a_odBoxOk 2
      ⟨2733, 2741, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_98 :
    m9t01u_03a_odBoxOk 2
      ⟨2741, 2749, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_99 :
    m9t01u_03a_odBoxOk 2
      ⟨2749, 2757, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_100 :
    m9t01u_03a_odBoxOk 2
      ⟨2757, 2765, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_101 :
    m9t01u_03a_odBoxOk 2
      ⟨2765, 2773, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_102 :
    m9t01u_03a_odBoxOk 2
      ⟨2773, 2781, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od2_g0_103 :
    m9t01u_03a_odBoxOk 2
      ⟨2781, 2789, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t01u_03a_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨1957, 1965, 512, 45, 13, 1, false⟩, ⟨1965, 1973, 512, 45, 13, 1, false⟩,
   ⟨1973, 1981, 512, 45, 13, 1, false⟩, ⟨1981, 1989, 512, 45, 14, 1, false⟩,
   ⟨1989, 1997, 512, 45, 14, 1, false⟩, ⟨1997, 2005, 512, 45, 14, 1, false⟩,
   ⟨2005, 2013, 512, 45, 14, 1, false⟩, ⟨2013, 2021, 512, 45, 15, 1, false⟩,
   ⟨2021, 2029, 512, 45, 15, 1, false⟩, ⟨2029, 2037, 512, 45, 15, 1, false⟩,
   ⟨2037, 2045, 512, 45, 15, 1, false⟩, ⟨2045, 2053, 512, 45, 15, 1, false⟩,
   ⟨2053, 2061, 512, 44, 15, 1, false⟩, ⟨2061, 2069, 512, 44, 15, 1, false⟩,
   ⟨2069, 2077, 512, 44, 15, 1, false⟩, ⟨2077, 2085, 512, 44, 15, 1, false⟩,
   ⟨2085, 2093, 512, 44, 15, 1, false⟩, ⟨2093, 2101, 512, 44, 15, 1, false⟩,
   ⟨2101, 2109, 512, 44, 14, 1, false⟩, ⟨2109, 2117, 512, 44, 14, 1, false⟩,
   ⟨2117, 2125, 512, 44, 14, 1, false⟩, ⟨2125, 2133, 512, 44, 14, 1, false⟩,
   ⟨2133, 2141, 512, 44, 14, 1, false⟩, ⟨2141, 2149, 512, 44, 14, 1, false⟩,
   ⟨2149, 2157, 512, 44, 13, 1, false⟩, ⟨2157, 2165, 512, 44, 13, 1, false⟩,
   ⟨2165, 2173, 512, 44, 13, 1, false⟩, ⟨2173, 2181, 512, 44, 13, 1, false⟩,
   ⟨2181, 2189, 512, 44, 13, 1, false⟩, ⟨2189, 2197, 512, 44, 13, 1, false⟩,
   ⟨2197, 2205, 512, 44, 13, 1, false⟩, ⟨2205, 2213, 512, 44, 13, 1, false⟩,
   ⟨2213, 2221, 512, 44, 13, 1, false⟩, ⟨2221, 2229, 512, 44, 13, 1, false⟩,
   ⟨2229, 2237, 512, 44, 13, 1, false⟩, ⟨2237, 2245, 512, 44, 13, 1, false⟩,
   ⟨2245, 2253, 512, 44, 13, 1, false⟩, ⟨2253, 2261, 512, 44, 13, 1, false⟩,
   ⟨2261, 2269, 512, 44, 13, 1, false⟩, ⟨2269, 2277, 512, 44, 13, 1, false⟩,
   ⟨2277, 2285, 512, 44, 13, 1, false⟩, ⟨2285, 2293, 512, 44, 13, 1, false⟩,
   ⟨2293, 2301, 512, 44, 13, 1, false⟩, ⟨2301, 2309, 512, 44, 13, 1, false⟩,
   ⟨2309, 2317, 512, 44, 13, 1, false⟩, ⟨2317, 2325, 512, 44, 13, 1, false⟩,
   ⟨2325, 2333, 512, 44, 13, 1, false⟩, ⟨2333, 2341, 512, 44, 13, 1, false⟩,
   ⟨2341, 2349, 512, 44, 13, 1, false⟩, ⟨2349, 2357, 512, 44, 13, 1, false⟩,
   ⟨2357, 2365, 512, 44, 13, 1, false⟩, ⟨2365, 2373, 512, 44, 13, 1, false⟩,
   ⟨2373, 2381, 512, 44, 13, 1, false⟩, ⟨2381, 2389, 512, 44, 13, 1, false⟩,
   ⟨2389, 2397, 512, 44, 13, 1, false⟩, ⟨2397, 2405, 512, 44, 13, 1, false⟩,
   ⟨2405, 2413, 512, 44, 13, 1, false⟩, ⟨2413, 2421, 512, 44, 13, 1, false⟩,
   ⟨2421, 2429, 512, 44, 13, 1, false⟩, ⟨2429, 2437, 512, 44, 13, 1, false⟩]
private def m9t01u_03a_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨2437, 2445, 512, 44, 13, 1, false⟩, ⟨2445, 2453, 512, 44, 13, 1, false⟩,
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
   ⟨2677, 2685, 512, 43, 12, 1, false⟩, ⟨2685, 2693, 512, 43, 12, 1, false⟩,
   ⟨2693, 2701, 512, 43, 12, 1, false⟩, ⟨2701, 2709, 512, 43, 12, 1, false⟩,
   ⟨2709, 2717, 512, 43, 12, 1, false⟩, ⟨2717, 2725, 512, 43, 12, 1, false⟩,
   ⟨2725, 2733, 512, 43, 12, 1, false⟩, ⟨2733, 2741, 512, 43, 12, 1, false⟩,
   ⟨2741, 2749, 512, 43, 12, 1, false⟩, ⟨2749, 2757, 512, 43, 12, 1, false⟩,
   ⟨2757, 2765, 512, 43, 12, 1, false⟩, ⟨2765, 2773, 512, 43, 12, 1, false⟩,
   ⟨2773, 2781, 512, 43, 12, 1, false⟩, ⟨2781, 2789, 512, 43, 12, 1, false⟩]
private def m9t01u_03a_od2_g0_boxes : List OddFastBox :=
  m9t01u_03a_od2_g0_boxes_c0 ++ m9t01u_03a_od2_g0_boxes_c1
private theorem m9t01u_03a_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_pPos m9t01u_03a_pNeg m9t01u_03a_pPosCol m9t01u_03a_pNegCol
      1032 1033 2771 2772 2000 2 48 1 2789 512
      2437 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_pPos m9t01u_03a_pNeg m9t01u_03a_pPosCol m9t01u_03a_pNegCol
      1032 1033 2771 2772 2000 2 48 1 2789 512
      1957 512 (m9t01u_03a_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_59 <|
  hr
private theorem m9t01u_03a_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_pPos m9t01u_03a_pNeg m9t01u_03a_pPosCol m9t01u_03a_pNegCol
      1032 1033 2771 2772 2000 2 48 1 2789 512
      2437 512 m9t01u_03a_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od2_g0_103 <|
  checkOddSegFast_nil (by decide)
private theorem m9t01u_03a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_pPos m9t01u_03a_pNeg m9t01u_03a_pPosCol m9t01u_03a_pNegCol
      1032 1033 2771 2772 2000 2 48 1 2789 512
      1957 512 m9t01u_03a_od2_g0_boxes = true :=
  m9t01u_03a_od2_g0_ok_s0 <|
  m9t01u_03a_od2_g0_ok_last

private theorem m9t01u_03a_od2_g0 :
    OnRect 1032 1033 2771 2772 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_03a_alpha 48 1 2
        1957 512 2789 512) :=
  m9t01u_03a_gOddSeg 2 1957 512 (by decide) 2789 512 (by decide)
    m9t01u_03a_od2_g0_boxes rfl m9t01u_03a_od2_g0_ok

private theorem m9t01u_03a_od3_g0_0 :
    m9t01u_03a_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private def m9t01u_03a_od3_g0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 15, 1, true⟩]
private theorem m9t01u_03a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_pPos m9t01u_03a_pNeg m9t01u_03a_pPosCol m9t01u_03a_pNegCol
      1032 1033 2771 2772 2000 3 48 1 257 64 256 64 m9t01u_03a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9t01u_03a_od3_g0 :
    OnRect 1032 1033 2771 2772 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_03a_alpha 48 1 3
        256 64 257 64) :=
  m9t01u_03a_gOddSeg 3 256 64 (by decide) 257 64 (by decide)
    m9t01u_03a_od3_g0_boxes rfl m9t01u_03a_od3_g0_ok

private theorem m9t01u_03a_od3_g1_0 :
    m9t01u_03a_odBoxOk 3
      ⟨4553, 4566, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_1 :
    m9t01u_03a_odBoxOk 3
      ⟨4566, 4579, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_2 :
    m9t01u_03a_odBoxOk 3
      ⟨4579, 4592, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_3 :
    m9t01u_03a_odBoxOk 3
      ⟨4592, 4605, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_4 :
    m9t01u_03a_odBoxOk 3
      ⟨4605, 4618, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_5 :
    m9t01u_03a_odBoxOk 3
      ⟨9236, 9249, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_6 :
    m9t01u_03a_odBoxOk 3
      ⟨9249, 9262, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_7 :
    m9t01u_03a_odBoxOk 3
      ⟨9262, 9275, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_8 :
    m9t01u_03a_odBoxOk 3
      ⟨9275, 9288, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_9 :
    m9t01u_03a_odBoxOk 3
      ⟨9288, 9301, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_10 :
    m9t01u_03a_odBoxOk 3
      ⟨9301, 9314, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_11 :
    m9t01u_03a_odBoxOk 3
      ⟨9314, 9327, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_12 :
    m9t01u_03a_odBoxOk 3
      ⟨9327, 9340, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_13 :
    m9t01u_03a_odBoxOk 3
      ⟨9340, 9353, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_14 :
    m9t01u_03a_odBoxOk 3
      ⟨9353, 9366, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_15 :
    m9t01u_03a_odBoxOk 3
      ⟨9366, 9379, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_16 :
    m9t01u_03a_odBoxOk 3
      ⟨9379, 9392, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_17 :
    m9t01u_03a_odBoxOk 3
      ⟨9392, 9405, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_18 :
    m9t01u_03a_odBoxOk 3
      ⟨9405, 9418, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_19 :
    m9t01u_03a_odBoxOk 3
      ⟨9418, 9431, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_20 :
    m9t01u_03a_odBoxOk 3
      ⟨9431, 9444, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_21 :
    m9t01u_03a_odBoxOk 3
      ⟨9444, 9457, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_22 :
    m9t01u_03a_odBoxOk 3
      ⟨9457, 9470, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_23 :
    m9t01u_03a_odBoxOk 3
      ⟨9470, 9483, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_24 :
    m9t01u_03a_odBoxOk 3
      ⟨9483, 9496, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_25 :
    m9t01u_03a_odBoxOk 3
      ⟨9496, 9509, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_26 :
    m9t01u_03a_odBoxOk 3
      ⟨9509, 9522, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_27 :
    m9t01u_03a_odBoxOk 3
      ⟨9522, 9535, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_28 :
    m9t01u_03a_odBoxOk 3
      ⟨9535, 9548, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_29 :
    m9t01u_03a_odBoxOk 3
      ⟨4774, 4787, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_30 :
    m9t01u_03a_odBoxOk 3
      ⟨4787, 4800, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_31 :
    m9t01u_03a_odBoxOk 3
      ⟨4800, 4813, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_32 :
    m9t01u_03a_odBoxOk 3
      ⟨4813, 4826, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_33 :
    m9t01u_03a_odBoxOk 3
      ⟨4826, 4839, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_34 :
    m9t01u_03a_odBoxOk 3
      ⟨4839, 4852, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_35 :
    m9t01u_03a_odBoxOk 3
      ⟨4852, 4865, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_36 :
    m9t01u_03a_odBoxOk 3
      ⟨4865, 4878, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_37 :
    m9t01u_03a_odBoxOk 3
      ⟨4878, 4891, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_38 :
    m9t01u_03a_odBoxOk 3
      ⟨4891, 4904, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_39 :
    m9t01u_03a_odBoxOk 3
      ⟨4904, 4917, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_40 :
    m9t01u_03a_odBoxOk 3
      ⟨4917, 4930, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_41 :
    m9t01u_03a_odBoxOk 3
      ⟨4930, 4943, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_42 :
    m9t01u_03a_odBoxOk 3
      ⟨4943, 4956, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g1_43 :
    m9t01u_03a_odBoxOk 3
      ⟨4956, 4969, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t01u_03a_od3_g1_boxes : List OddFastBox :=
  [⟨4553, 4566, 1024, 44, 13, 1, true⟩, ⟨4566, 4579, 1024, 44, 13, 1, true⟩,
   ⟨4579, 4592, 1024, 44, 13, 1, true⟩, ⟨4592, 4605, 1024, 44, 14, 1, true⟩,
   ⟨4605, 4618, 1024, 44, 14, 1, true⟩, ⟨9236, 9249, 2048, 50, 13, 1, false⟩,
   ⟨9249, 9262, 2048, 50, 13, 1, false⟩, ⟨9262, 9275, 2048, 50, 13, 1, false⟩,
   ⟨9275, 9288, 2048, 50, 13, 1, false⟩, ⟨9288, 9301, 2048, 50, 14, 1, false⟩,
   ⟨9301, 9314, 2048, 50, 14, 1, false⟩, ⟨9314, 9327, 2048, 50, 14, 1, false⟩,
   ⟨9327, 9340, 2048, 50, 14, 1, false⟩, ⟨9340, 9353, 2048, 50, 14, 1, false⟩,
   ⟨9353, 9366, 2048, 50, 14, 1, false⟩, ⟨9366, 9379, 2048, 50, 14, 1, false⟩,
   ⟨9379, 9392, 2048, 50, 14, 1, false⟩, ⟨9392, 9405, 2048, 50, 14, 1, false⟩,
   ⟨9405, 9418, 2048, 50, 14, 1, false⟩, ⟨9418, 9431, 2048, 50, 14, 1, false⟩,
   ⟨9431, 9444, 2048, 50, 14, 1, false⟩, ⟨9444, 9457, 2048, 50, 14, 1, false⟩,
   ⟨9457, 9470, 2048, 50, 14, 1, false⟩, ⟨9470, 9483, 2048, 50, 14, 1, false⟩,
   ⟨9483, 9496, 2048, 50, 14, 1, false⟩, ⟨9496, 9509, 2048, 50, 14, 1, false⟩,
   ⟨9509, 9522, 2048, 50, 14, 1, false⟩, ⟨9522, 9535, 2048, 50, 14, 1, false⟩,
   ⟨9535, 9548, 2048, 50, 14, 1, false⟩, ⟨4774, 4787, 1024, 44, 16, 1, false⟩,
   ⟨4787, 4800, 1024, 44, 15, 1, false⟩, ⟨4800, 4813, 1024, 44, 15, 1, false⟩,
   ⟨4813, 4826, 1024, 44, 14, 1, false⟩, ⟨4826, 4839, 1024, 44, 14, 1, false⟩,
   ⟨4839, 4852, 1024, 44, 14, 1, false⟩, ⟨4852, 4865, 1024, 44, 14, 1, false⟩,
   ⟨4865, 4878, 1024, 44, 14, 1, false⟩, ⟨4878, 4891, 1024, 44, 14, 1, false⟩,
   ⟨4891, 4904, 1024, 44, 13, 1, false⟩, ⟨4904, 4917, 1024, 44, 13, 1, false⟩,
   ⟨4917, 4930, 1024, 44, 13, 1, false⟩, ⟨4930, 4943, 1024, 44, 13, 1, false⟩,
   ⟨4943, 4956, 1024, 44, 13, 1, false⟩, ⟨4956, 4969, 1024, 44, 13, 1, false⟩]
private theorem m9t01u_03a_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_pPos m9t01u_03a_pNeg m9t01u_03a_pPosCol m9t01u_03a_pNegCol
      1032 1033 2771 2772 2000 3 48 1 4969 1024 4553 1024 m9t01u_03a_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g1_43 <|
  checkOddSegFast_nil (by decide)

private theorem m9t01u_03a_od3_g1 :
    OnRect 1032 1033 2771 2772 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_03a_alpha 48 1 3
        4553 1024 4969 1024) :=
  m9t01u_03a_gOddSeg 3 4553 1024 (by decide) 4969 1024 (by decide)
    m9t01u_03a_od3_g1_boxes rfl m9t01u_03a_od3_g1_ok

private theorem m9t01u_03a_od3_g2_0 :
    m9t01u_03a_odBoxOk 3
      ⟨5306, 5327, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_1 :
    m9t01u_03a_odBoxOk 3
      ⟨5327, 5348, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_2 :
    m9t01u_03a_odBoxOk 3
      ⟨5348, 5369, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_3 :
    m9t01u_03a_odBoxOk 3
      ⟨10738, 10759, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_4 :
    m9t01u_03a_odBoxOk 3
      ⟨10759, 10780, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_5 :
    m9t01u_03a_odBoxOk 3
      ⟨10780, 10801, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_6 :
    m9t01u_03a_odBoxOk 3
      ⟨10801, 10822, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_7 :
    m9t01u_03a_odBoxOk 3
      ⟨10822, 10843, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_8 :
    m9t01u_03a_odBoxOk 3
      ⟨10843, 10864, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_9 :
    m9t01u_03a_odBoxOk 3
      ⟨10864, 10885, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_10 :
    m9t01u_03a_odBoxOk 3
      ⟨10885, 10906, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_11 :
    m9t01u_03a_odBoxOk 3
      ⟨10906, 10927, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_12 :
    m9t01u_03a_odBoxOk 3
      ⟨10927, 10948, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_13 :
    m9t01u_03a_odBoxOk 3
      ⟨10948, 10969, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_14 :
    m9t01u_03a_odBoxOk 3
      ⟨10969, 10990, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_15 :
    m9t01u_03a_odBoxOk 3
      ⟨10990, 11011, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_16 :
    m9t01u_03a_odBoxOk 3
      ⟨11011, 11032, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_17 :
    m9t01u_03a_odBoxOk 3
      ⟨11032, 11053, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_18 :
    m9t01u_03a_odBoxOk 3
      ⟨11053, 11074, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_19 :
    m9t01u_03a_odBoxOk 3
      ⟨11074, 11095, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_20 :
    m9t01u_03a_odBoxOk 3
      ⟨11095, 11116, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_21 :
    m9t01u_03a_odBoxOk 3
      ⟨11116, 11137, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_22 :
    m9t01u_03a_odBoxOk 3
      ⟨11137, 11158, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_23 :
    m9t01u_03a_odBoxOk 3
      ⟨11158, 11179, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_24 :
    m9t01u_03a_odBoxOk 3
      ⟨11179, 11221, 2048, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_25 :
    m9t01u_03a_odBoxOk 3
      ⟨22442, 22505, 4096, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od3_g2_26 :
    m9t01u_03a_odBoxOk 3
      ⟨22505, 22568, 4096, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t01u_03a_od3_g2_boxes : List OddFastBox :=
  [⟨5306, 5327, 1024, 43, 14, 1, false⟩, ⟨5327, 5348, 1024, 43, 14, 1, false⟩,
   ⟨5348, 5369, 1024, 43, 15, 1, false⟩, ⟨10738, 10759, 2048, 43, 12, 1, false⟩,
   ⟨10759, 10780, 2048, 43, 12, 1, false⟩, ⟨10780, 10801, 2048, 43, 12, 1, false⟩,
   ⟨10801, 10822, 2048, 43, 12, 1, false⟩, ⟨10822, 10843, 2048, 43, 12, 1, false⟩,
   ⟨10843, 10864, 2048, 43, 12, 1, false⟩, ⟨10864, 10885, 2048, 43, 12, 1, false⟩,
   ⟨10885, 10906, 2048, 43, 13, 1, false⟩, ⟨10906, 10927, 2048, 43, 13, 1, false⟩,
   ⟨10927, 10948, 2048, 43, 13, 1, false⟩, ⟨10948, 10969, 2048, 43, 13, 1, false⟩,
   ⟨10969, 10990, 2048, 43, 13, 1, false⟩, ⟨10990, 11011, 2048, 43, 13, 1, false⟩,
   ⟨11011, 11032, 2048, 43, 13, 1, false⟩, ⟨11032, 11053, 2048, 43, 13, 1, false⟩,
   ⟨11053, 11074, 2048, 43, 13, 1, false⟩, ⟨11074, 11095, 2048, 43, 12, 1, false⟩,
   ⟨11095, 11116, 2048, 43, 12, 1, false⟩, ⟨11116, 11137, 2048, 43, 12, 1, false⟩,
   ⟨11137, 11158, 2048, 43, 12, 1, false⟩, ⟨11158, 11179, 2048, 43, 12, 1, false⟩,
   ⟨11179, 11221, 2048, 43, 15, 1, false⟩, ⟨22442, 22505, 4096, 43, 13, 1, false⟩,
   ⟨22505, 22568, 4096, 43, 12, 1, false⟩]
private theorem m9t01u_03a_od3_g2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_pPos m9t01u_03a_pNeg m9t01u_03a_pPosCol m9t01u_03a_pNegCol
      1032 1033 2771 2772 2000 3 48 1 22568 4096 5306 1024 m9t01u_03a_od3_g2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od3_g2_26 <|
  checkOddSegFast_nil (by decide)

private theorem m9t01u_03a_od3_g2 :
    OnRect 1032 1033 2771 2772 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_03a_alpha 48 1 3
        5306 1024 22568 4096) :=
  m9t01u_03a_gOddSeg 3 5306 1024 (by decide) 22568 4096 (by decide)
    m9t01u_03a_od3_g2_boxes rfl m9t01u_03a_od3_g2_ok

private theorem m9t01u_03a_od4_g0_0 :
    m9t01u_03a_odBoxOk 4
      ⟨6225, 6235, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od4_g0_1 :
    m9t01u_03a_odBoxOk 4
      ⟨6235, 6245, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od4_g0_2 :
    m9t01u_03a_odBoxOk 4
      ⟨6245, 6255, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od4_g0_3 :
    m9t01u_03a_odBoxOk 4
      ⟨6255, 6265, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od4_g0_4 :
    m9t01u_03a_odBoxOk 4
      ⟨6265, 6275, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od4_g0_5 :
    m9t01u_03a_odBoxOk 4
      ⟨6275, 6285, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od4_g0_6 :
    m9t01u_03a_odBoxOk 4
      ⟨6285, 6295, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od4_g0_7 :
    m9t01u_03a_odBoxOk 4
      ⟨6295, 6305, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t01u_03a_od4_g0_boxes : List OddFastBox :=
  [⟨6225, 6235, 1024, 42, 12, 1, false⟩, ⟨6235, 6245, 1024, 42, 13, 1, false⟩,
   ⟨6245, 6255, 1024, 42, 13, 1, false⟩, ⟨6255, 6265, 1024, 42, 13, 1, false⟩,
   ⟨6265, 6275, 1024, 42, 13, 1, false⟩, ⟨6275, 6285, 1024, 42, 13, 1, false⟩,
   ⟨6285, 6295, 1024, 42, 13, 1, false⟩, ⟨6295, 6305, 1024, 42, 12, 1, false⟩]
private theorem m9t01u_03a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_pPos m9t01u_03a_pNeg m9t01u_03a_pPosCol m9t01u_03a_pNegCol
      1032 1033 2771 2772 2000 4 48 1 6305 1024 6225 1024 m9t01u_03a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t01u_03a_od4_g0 :
    OnRect 1032 1033 2771 2772 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_03a_alpha 48 1 4
        6225 1024 6305 1024) :=
  m9t01u_03a_gOddSeg 4 6225 1024 (by decide) 6305 1024 (by decide)
    m9t01u_03a_od4_g0_boxes rfl m9t01u_03a_od4_g0_ok

private theorem m9t01u_03a_od5_g0_0 :
    m9t01u_03a_odBoxOk 5
      ⟨6531, 6551, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g0_1 :
    m9t01u_03a_odBoxOk 5
      ⟨6551, 6571, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g0_2 :
    m9t01u_03a_odBoxOk 5
      ⟨6571, 6591, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g0_3 :
    m9t01u_03a_odBoxOk 5
      ⟨6591, 6611, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g0_4 :
    m9t01u_03a_odBoxOk 5
      ⟨6611, 6631, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g0_5 :
    m9t01u_03a_odBoxOk 5
      ⟨6631, 6651, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g0_6 :
    m9t01u_03a_odBoxOk 5
      ⟨6651, 6671, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g0_7 :
    m9t01u_03a_odBoxOk 5
      ⟨6671, 6681, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g0_8 :
    m9t01u_03a_odBoxOk 5
      ⟨6681, 6691, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t01u_03a_od5_g0_boxes : List OddFastBox :=
  [⟨6531, 6551, 1024, 42, 13, 1, true⟩, ⟨6551, 6571, 1024, 42, 14, 1, true⟩,
   ⟨6571, 6591, 1024, 42, 14, 1, true⟩, ⟨6591, 6611, 1024, 42, 14, 1, true⟩,
   ⟨6611, 6631, 1024, 42, 14, 1, true⟩, ⟨6631, 6651, 1024, 42, 13, 1, true⟩,
   ⟨6651, 6671, 1024, 42, 13, 1, true⟩, ⟨6671, 6681, 1024, 42, 12, 1, false⟩,
   ⟨6681, 6691, 1024, 42, 12, 1, false⟩]
private theorem m9t01u_03a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_pPos m9t01u_03a_pNeg m9t01u_03a_pPosCol m9t01u_03a_pNegCol
      1032 1033 2771 2772 2000 5 48 1 6691 1024 6531 1024 m9t01u_03a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g0_8 <|
  checkOddSegFast_nil (by decide)

private theorem m9t01u_03a_od5_g0 :
    OnRect 1032 1033 2771 2772 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_03a_alpha 48 1 5
        6531 1024 6691 1024) :=
  m9t01u_03a_gOddSeg 5 6531 1024 (by decide) 6691 1024 (by decide)
    m9t01u_03a_od5_g0_boxes rfl m9t01u_03a_od5_g0_ok

private theorem m9t01u_03a_od5_g1_0 :
    m9t01u_03a_odBoxOk 5
      ⟨6991, 7004, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g1_1 :
    m9t01u_03a_odBoxOk 5
      ⟨7004, 7017, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g1_2 :
    m9t01u_03a_odBoxOk 5
      ⟨7017, 7030, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g1_3 :
    m9t01u_03a_odBoxOk 5
      ⟨7030, 7043, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g1_4 :
    m9t01u_03a_odBoxOk 5
      ⟨7043, 7056, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g1_5 :
    m9t01u_03a_odBoxOk 5
      ⟨7056, 7069, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g1_6 :
    m9t01u_03a_odBoxOk 5
      ⟨7069, 7082, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g1_7 :
    m9t01u_03a_odBoxOk 5
      ⟨7082, 7095, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g1_8 :
    m9t01u_03a_odBoxOk 5
      ⟨7095, 7108, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g1_9 :
    m9t01u_03a_odBoxOk 5
      ⟨7108, 7121, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g1_10 :
    m9t01u_03a_odBoxOk 5
      ⟨7121, 7134, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g1_11 :
    m9t01u_03a_odBoxOk 5
      ⟨7134, 7147, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g1_12 :
    m9t01u_03a_odBoxOk 5
      ⟨7147, 7160, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g1_13 :
    m9t01u_03a_odBoxOk 5
      ⟨7160, 7173, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g1_14 :
    m9t01u_03a_odBoxOk 5
      ⟨7173, 7186, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od5_g1_15 :
    m9t01u_03a_odBoxOk 5
      ⟨7186, 7199, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t01u_03a_od5_g1_boxes : List OddFastBox :=
  [⟨6991, 7004, 1024, 42, 12, 1, false⟩, ⟨7004, 7017, 1024, 42, 12, 1, false⟩,
   ⟨7017, 7030, 1024, 42, 12, 1, false⟩, ⟨7030, 7043, 1024, 42, 12, 1, false⟩,
   ⟨7043, 7056, 1024, 42, 13, 1, false⟩, ⟨7056, 7069, 1024, 42, 13, 1, false⟩,
   ⟨7069, 7082, 1024, 42, 13, 1, false⟩, ⟨7082, 7095, 1024, 42, 13, 1, false⟩,
   ⟨7095, 7108, 1024, 42, 13, 1, false⟩, ⟨7108, 7121, 1024, 42, 13, 1, false⟩,
   ⟨7121, 7134, 1024, 42, 13, 1, false⟩, ⟨7134, 7147, 1024, 42, 13, 1, false⟩,
   ⟨7147, 7160, 1024, 42, 13, 1, false⟩, ⟨7160, 7173, 1024, 42, 12, 1, false⟩,
   ⟨7173, 7186, 1024, 41, 12, 1, false⟩, ⟨7186, 7199, 1024, 41, 12, 1, false⟩]
private theorem m9t01u_03a_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_pPos m9t01u_03a_pNeg m9t01u_03a_pPosCol m9t01u_03a_pNegCol
      1032 1033 2771 2772 2000 5 48 1 7199 1024 6991 1024 m9t01u_03a_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od5_g1_15 <|
  checkOddSegFast_nil (by decide)

private theorem m9t01u_03a_od5_g1 :
    OnRect 1032 1033 2771 2772 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_03a_alpha 48 1 5
        6991 1024 7199 1024) :=
  m9t01u_03a_gOddSeg 5 6991 1024 (by decide) 7199 1024 (by decide)
    m9t01u_03a_od5_g1_boxes rfl m9t01u_03a_od5_g1_ok

private theorem m9t01u_03a_od6_g0_0 :
    m9t01u_03a_odBoxOk 6
      ⟨1999, 2002, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od6_g0_1 :
    m9t01u_03a_odBoxOk 6
      ⟨2002, 2005, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od6_g0_2 :
    m9t01u_03a_odBoxOk 6
      ⟨2005, 2011, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t01u_03a_od6_g0_boxes : List OddFastBox :=
  [⟨1999, 2002, 256, 41, 11, 1, false⟩, ⟨2002, 2005, 256, 41, 11, 1, false⟩,
   ⟨2005, 2011, 256, 41, 14, 1, false⟩]
private theorem m9t01u_03a_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_pPos m9t01u_03a_pNeg m9t01u_03a_pPosCol m9t01u_03a_pNegCol
      1032 1033 2771 2772 2000 6 48 1 2011 256 1999 256 m9t01u_03a_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od6_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem m9t01u_03a_od6_g0 :
    OnRect 1032 1033 2771 2772 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_03a_alpha 48 1 6
        1999 256 2011 256) :=
  m9t01u_03a_gOddSeg 6 1999 256 (by decide) 2011 256 (by decide)
    m9t01u_03a_od6_g0_boxes rfl m9t01u_03a_od6_g0_ok

private theorem m9t01u_03a_od8_g0_0 :
    m9t01u_03a_odBoxOk 8
      ⟨2599, 2605, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od8_g0_1 :
    m9t01u_03a_odBoxOk 8
      ⟨2605, 2611, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private def m9t01u_03a_od8_g0_boxes : List OddFastBox :=
  [⟨2599, 2605, 256, 38, 10, 1, false⟩, ⟨2605, 2611, 256, 38, 10, 1, false⟩]
private theorem m9t01u_03a_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_pPos m9t01u_03a_pNeg m9t01u_03a_pPosCol m9t01u_03a_pNegCol
      1032 1033 2771 2772 2000 8 48 1 2611 256 2599 256 m9t01u_03a_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t01u_03a_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t01u_03a_od8_g0 :
    OnRect 1032 1033 2771 2772 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t01u_03a_alpha 48 1 8
        2599 256 2611 256) :=
  m9t01u_03a_gOddSeg 8 2599 256 (by decide) 2611 256 (by decide)
    m9t01u_03a_od8_g0_boxes rfl m9t01u_03a_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
