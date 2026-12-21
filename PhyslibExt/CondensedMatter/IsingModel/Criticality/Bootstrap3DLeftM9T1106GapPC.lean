/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1106Core

/-!
# Tile-level gap boxes for `m9t11_06` (windows the parent `pcp046` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t11_06_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t11_06_m11 m9t11_06_m12 m9t11_06_m22
      m9t11_06_m11Col m9t11_06_m12Col m9t11_06_m22Col
      m9t11_06_hsI m9t11_06_hσI m9t11_06_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2810 2811 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t11_06_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t11_06_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t11_06_m11 m9t11_06_m12 m9t11_06_m22
    m9t11_06_m11Col m9t11_06_m12Col m9t11_06_m22Col
    (by decide) (by decide) (by decide) m9t11_06_mat_ok
    m9t11_06_m11Col_ok m9t11_06_m12Col_ok m9t11_06_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t11_06_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t11_06_pPos m9t11_06_pNeg
      m9t11_06_pPosCol m9t11_06_pNegCol
      1032 1034 2810 2811 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2810 2811 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t11_06_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t11_06_δ0I.Mem s35_scale
      (((2810 + 2811 - (1032 + 1034) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t11_06_hδI.Mem s35_scale
      (((2811 - 2810 + (1034 - 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t11_06_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t11_06_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t11_06_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t11_06_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t11_06_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t11_06_psi_ok
    m9t11_06_pPosCol_ok m9t11_06_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t11_06_ev2_g0_0 :
    m9t11_06_evBoxOk 2
      ⟨384, 385, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t11_06_ev2_g0_1 :
    m9t11_06_evBoxOk 2
      ⟨385, 386, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private def m9t11_06_ev2_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 8, 1⟩, ⟨385, 386, 128, 23, 7, 1⟩]
private theorem m9t11_06_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9t11_06_m11 m9t11_06_m12 m9t11_06_m22
      m9t11_06_m11Col m9t11_06_m12Col m9t11_06_m22Col
      m9t11_06_hsI m9t11_06_hσI m9t11_06_heI
      2 48 1 386 128 384 128 m9t11_06_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9t11_06_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t11_06_ev2_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m9t11_06_ev2_g0 :
    OnRect 1032 1034 2810 2811 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t11_06_alpha 48 1 2
        384 128 386 128) :=
  m9t11_06_gEvenSeg 2 384 128 (by decide) 386 128 (by decide)
    m9t11_06_ev2_g0_boxes rfl m9t11_06_ev2_g0_ok

private theorem m9t11_06_od1_g0_0 :
    m9t11_06_odBoxOk 1
      ⟨415, 417, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od1_g0_1 :
    m9t11_06_odBoxOk 1
      ⟨417, 419, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od1_g0_2 :
    m9t11_06_odBoxOk 1
      ⟨419, 421, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od1_g0_3 :
    m9t11_06_odBoxOk 1
      ⟨421, 423, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od1_g0_4 :
    m9t11_06_odBoxOk 1
      ⟨423, 425, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od1_g0_5 :
    m9t11_06_odBoxOk 1
      ⟨425, 427, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od1_g0_6 :
    m9t11_06_odBoxOk 1
      ⟨427, 429, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od1_g0_7 :
    m9t11_06_odBoxOk 1
      ⟨429, 431, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t11_06_od1_g0_boxes : List OddFastBox :=
  [⟨415, 417, 128, 45, 12, 1, false⟩, ⟨417, 419, 128, 45, 12, 1, false⟩,
   ⟨419, 421, 128, 45, 12, 1, false⟩, ⟨421, 423, 128, 45, 12, 1, false⟩,
   ⟨423, 425, 128, 45, 12, 1, false⟩, ⟨425, 427, 128, 45, 12, 1, false⟩,
   ⟨427, 429, 128, 45, 12, 1, false⟩, ⟨429, 431, 128, 45, 12, 1, false⟩]
private theorem m9t11_06_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t11_06_pPos m9t11_06_pNeg m9t11_06_pPosCol m9t11_06_pNegCol
      1032 1034 2810 2811 2000 1 48 1 431 128 415 128 m9t11_06_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od1_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od1_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od1_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od1_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od1_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t11_06_od1_g0 :
    OnRect 1032 1034 2810 2811 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t11_06_alpha 48 1 1
        415 128 431 128) :=
  m9t11_06_gOddSeg 1 415 128 (by decide) 431 128 (by decide)
    m9t11_06_od1_g0_boxes rfl m9t11_06_od1_g0_ok

private theorem m9t11_06_od2_g0_0 :
    m9t11_06_odBoxOk 2
      ⟨2017, 2025, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_1 :
    m9t11_06_odBoxOk 2
      ⟨2025, 2033, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_2 :
    m9t11_06_odBoxOk 2
      ⟨2033, 2041, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_3 :
    m9t11_06_odBoxOk 2
      ⟨2041, 2049, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_4 :
    m9t11_06_odBoxOk 2
      ⟨2049, 2057, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_5 :
    m9t11_06_odBoxOk 2
      ⟨2057, 2065, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_6 :
    m9t11_06_odBoxOk 2
      ⟨2065, 2073, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_7 :
    m9t11_06_odBoxOk 2
      ⟨2073, 2081, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_8 :
    m9t11_06_odBoxOk 2
      ⟨2081, 2089, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_9 :
    m9t11_06_odBoxOk 2
      ⟨2089, 2093, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_10 :
    m9t11_06_odBoxOk 2
      ⟨2093, 2097, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_11 :
    m9t11_06_odBoxOk 2
      ⟨2097, 2101, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_12 :
    m9t11_06_odBoxOk 2
      ⟨2101, 2105, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_13 :
    m9t11_06_odBoxOk 2
      ⟨2105, 2109, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_14 :
    m9t11_06_odBoxOk 2
      ⟨2109, 2113, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_15 :
    m9t11_06_odBoxOk 2
      ⟨2113, 2117, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_16 :
    m9t11_06_odBoxOk 2
      ⟨2117, 2121, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_17 :
    m9t11_06_odBoxOk 2
      ⟨2121, 2125, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_18 :
    m9t11_06_odBoxOk 2
      ⟨2125, 2129, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_19 :
    m9t11_06_odBoxOk 2
      ⟨2129, 2133, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_20 :
    m9t11_06_odBoxOk 2
      ⟨2133, 2137, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_21 :
    m9t11_06_odBoxOk 2
      ⟨2137, 2141, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_22 :
    m9t11_06_odBoxOk 2
      ⟨2141, 2145, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_23 :
    m9t11_06_odBoxOk 2
      ⟨2145, 2149, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_24 :
    m9t11_06_odBoxOk 2
      ⟨2149, 2153, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_25 :
    m9t11_06_odBoxOk 2
      ⟨2153, 2157, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_26 :
    m9t11_06_odBoxOk 2
      ⟨2157, 2161, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_27 :
    m9t11_06_odBoxOk 2
      ⟨2161, 2165, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_28 :
    m9t11_06_odBoxOk 2
      ⟨2165, 2169, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_29 :
    m9t11_06_odBoxOk 2
      ⟨2169, 2173, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_30 :
    m9t11_06_odBoxOk 2
      ⟨2173, 2177, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_31 :
    m9t11_06_odBoxOk 2
      ⟨2177, 2181, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_32 :
    m9t11_06_odBoxOk 2
      ⟨2181, 2185, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_33 :
    m9t11_06_odBoxOk 2
      ⟨2185, 2189, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_34 :
    m9t11_06_odBoxOk 2
      ⟨2189, 2193, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_35 :
    m9t11_06_odBoxOk 2
      ⟨2193, 2201, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_36 :
    m9t11_06_odBoxOk 2
      ⟨2201, 2209, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_37 :
    m9t11_06_odBoxOk 2
      ⟨2209, 2217, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_38 :
    m9t11_06_odBoxOk 2
      ⟨2217, 2225, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_39 :
    m9t11_06_odBoxOk 2
      ⟨2225, 2233, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_40 :
    m9t11_06_odBoxOk 2
      ⟨2233, 2241, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_41 :
    m9t11_06_odBoxOk 2
      ⟨2241, 2249, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_42 :
    m9t11_06_odBoxOk 2
      ⟨2249, 2257, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_43 :
    m9t11_06_odBoxOk 2
      ⟨2257, 2265, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_44 :
    m9t11_06_odBoxOk 2
      ⟨2265, 2273, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_45 :
    m9t11_06_odBoxOk 2
      ⟨2273, 2281, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_46 :
    m9t11_06_odBoxOk 2
      ⟨2281, 2289, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_47 :
    m9t11_06_odBoxOk 2
      ⟨2289, 2297, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_48 :
    m9t11_06_odBoxOk 2
      ⟨2297, 2305, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_49 :
    m9t11_06_odBoxOk 2
      ⟨2305, 2313, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_50 :
    m9t11_06_odBoxOk 2
      ⟨2313, 2321, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_51 :
    m9t11_06_odBoxOk 2
      ⟨2321, 2329, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_52 :
    m9t11_06_odBoxOk 2
      ⟨2329, 2337, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_53 :
    m9t11_06_odBoxOk 2
      ⟨2337, 2345, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_54 :
    m9t11_06_odBoxOk 2
      ⟨2345, 2353, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_55 :
    m9t11_06_odBoxOk 2
      ⟨2353, 2361, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_56 :
    m9t11_06_odBoxOk 2
      ⟨2361, 2369, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_57 :
    m9t11_06_odBoxOk 2
      ⟨2369, 2377, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_58 :
    m9t11_06_odBoxOk 2
      ⟨2377, 2385, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_59 :
    m9t11_06_odBoxOk 2
      ⟨2385, 2393, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_60 :
    m9t11_06_odBoxOk 2
      ⟨2393, 2401, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_61 :
    m9t11_06_odBoxOk 2
      ⟨2401, 2409, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_62 :
    m9t11_06_odBoxOk 2
      ⟨2409, 2417, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_63 :
    m9t11_06_odBoxOk 2
      ⟨2417, 2425, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_64 :
    m9t11_06_odBoxOk 2
      ⟨2425, 2433, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_65 :
    m9t11_06_odBoxOk 2
      ⟨2433, 2441, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_66 :
    m9t11_06_odBoxOk 2
      ⟨2441, 2449, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_67 :
    m9t11_06_odBoxOk 2
      ⟨2449, 2457, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_68 :
    m9t11_06_odBoxOk 2
      ⟨2457, 2465, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_69 :
    m9t11_06_odBoxOk 2
      ⟨2465, 2473, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_70 :
    m9t11_06_odBoxOk 2
      ⟨2473, 2481, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_71 :
    m9t11_06_odBoxOk 2
      ⟨2481, 2489, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_72 :
    m9t11_06_odBoxOk 2
      ⟨2489, 2497, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_73 :
    m9t11_06_odBoxOk 2
      ⟨2497, 2505, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_74 :
    m9t11_06_odBoxOk 2
      ⟨2505, 2513, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_75 :
    m9t11_06_odBoxOk 2
      ⟨2513, 2521, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_76 :
    m9t11_06_odBoxOk 2
      ⟨2521, 2529, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_77 :
    m9t11_06_odBoxOk 2
      ⟨2529, 2537, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_78 :
    m9t11_06_odBoxOk 2
      ⟨2537, 2545, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_79 :
    m9t11_06_odBoxOk 2
      ⟨2545, 2553, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_80 :
    m9t11_06_odBoxOk 2
      ⟨2553, 2561, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od2_g0_81 :
    m9t11_06_odBoxOk 2
      ⟨2561, 2569, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def m9t11_06_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨2017, 2025, 512, 45, 13, 1, false⟩, ⟨2025, 2033, 512, 45, 13, 1, false⟩,
   ⟨2033, 2041, 512, 45, 13, 1, false⟩, ⟨2041, 2049, 512, 45, 13, 1, false⟩,
   ⟨2049, 2057, 512, 44, 13, 1, false⟩, ⟨2057, 2065, 512, 44, 13, 1, false⟩,
   ⟨2065, 2073, 512, 44, 14, 1, false⟩, ⟨2073, 2081, 512, 44, 14, 1, false⟩,
   ⟨2081, 2089, 512, 44, 15, 1, false⟩, ⟨2089, 2093, 512, 44, 13, 1, false⟩,
   ⟨2093, 2097, 512, 44, 13, 1, false⟩, ⟨2097, 2101, 512, 44, 13, 1, false⟩,
   ⟨2101, 2105, 512, 44, 13, 1, false⟩, ⟨2105, 2109, 512, 44, 13, 1, false⟩,
   ⟨2109, 2113, 512, 44, 13, 1, false⟩, ⟨2113, 2117, 512, 44, 13, 1, false⟩,
   ⟨2117, 2121, 512, 44, 13, 1, false⟩, ⟨2121, 2125, 512, 44, 13, 1, false⟩,
   ⟨2125, 2129, 512, 44, 13, 1, false⟩, ⟨2129, 2133, 512, 44, 13, 1, false⟩,
   ⟨2133, 2137, 512, 44, 13, 1, false⟩, ⟨2137, 2141, 512, 44, 13, 1, false⟩,
   ⟨2141, 2145, 512, 44, 13, 1, false⟩, ⟨2145, 2149, 512, 44, 13, 1, false⟩,
   ⟨2149, 2153, 512, 44, 13, 1, false⟩, ⟨2153, 2157, 512, 44, 13, 1, false⟩,
   ⟨2157, 2161, 512, 44, 13, 1, false⟩, ⟨2161, 2165, 512, 44, 13, 1, false⟩,
   ⟨2165, 2169, 512, 44, 13, 1, false⟩, ⟨2169, 2173, 512, 44, 13, 1, false⟩,
   ⟨2173, 2177, 512, 44, 13, 1, false⟩, ⟨2177, 2181, 512, 44, 13, 1, false⟩,
   ⟨2181, 2185, 512, 44, 13, 1, false⟩, ⟨2185, 2189, 512, 44, 13, 1, false⟩,
   ⟨2189, 2193, 512, 44, 13, 1, false⟩, ⟨2193, 2201, 512, 44, 15, 1, false⟩,
   ⟨2201, 2209, 512, 44, 15, 1, false⟩, ⟨2209, 2217, 512, 44, 14, 1, false⟩,
   ⟨2217, 2225, 512, 44, 14, 1, false⟩, ⟨2225, 2233, 512, 44, 13, 1, false⟩,
   ⟨2233, 2241, 512, 44, 13, 1, false⟩, ⟨2241, 2249, 512, 44, 13, 1, false⟩,
   ⟨2249, 2257, 512, 44, 13, 1, false⟩, ⟨2257, 2265, 512, 44, 13, 1, false⟩,
   ⟨2265, 2273, 512, 44, 13, 1, false⟩, ⟨2273, 2281, 512, 44, 13, 1, false⟩,
   ⟨2281, 2289, 512, 44, 13, 1, false⟩, ⟨2289, 2297, 512, 44, 13, 1, false⟩,
   ⟨2297, 2305, 512, 44, 13, 1, false⟩, ⟨2305, 2313, 512, 44, 13, 1, false⟩,
   ⟨2313, 2321, 512, 44, 13, 1, false⟩, ⟨2321, 2329, 512, 44, 13, 1, false⟩,
   ⟨2329, 2337, 512, 44, 13, 1, false⟩, ⟨2337, 2345, 512, 44, 13, 1, false⟩,
   ⟨2345, 2353, 512, 44, 13, 1, false⟩, ⟨2353, 2361, 512, 44, 12, 1, false⟩,
   ⟨2361, 2369, 512, 44, 12, 1, false⟩, ⟨2369, 2377, 512, 44, 12, 1, false⟩,
   ⟨2377, 2385, 512, 44, 12, 1, false⟩, ⟨2385, 2393, 512, 44, 12, 1, false⟩]
private def m9t11_06_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨2393, 2401, 512, 44, 12, 1, false⟩, ⟨2401, 2409, 512, 44, 12, 1, false⟩,
   ⟨2409, 2417, 512, 44, 12, 1, false⟩, ⟨2417, 2425, 512, 44, 12, 1, false⟩,
   ⟨2425, 2433, 512, 44, 12, 1, false⟩, ⟨2433, 2441, 512, 44, 12, 1, false⟩,
   ⟨2441, 2449, 512, 44, 12, 1, false⟩, ⟨2449, 2457, 512, 44, 12, 1, false⟩,
   ⟨2457, 2465, 512, 44, 12, 1, false⟩, ⟨2465, 2473, 512, 44, 12, 1, false⟩,
   ⟨2473, 2481, 512, 44, 12, 1, false⟩, ⟨2481, 2489, 512, 44, 12, 1, false⟩,
   ⟨2489, 2497, 512, 44, 12, 1, false⟩, ⟨2497, 2505, 512, 44, 12, 1, false⟩,
   ⟨2505, 2513, 512, 44, 11, 1, false⟩, ⟨2513, 2521, 512, 44, 11, 1, false⟩,
   ⟨2521, 2529, 512, 44, 11, 1, false⟩, ⟨2529, 2537, 512, 44, 11, 1, false⟩,
   ⟨2537, 2545, 512, 44, 11, 1, false⟩, ⟨2545, 2553, 512, 44, 11, 1, false⟩,
   ⟨2553, 2561, 512, 44, 11, 1, false⟩, ⟨2561, 2569, 512, 43, 11, 1, false⟩]
private def m9t11_06_od2_g0_boxes : List OddFastBox :=
  m9t11_06_od2_g0_boxes_c0 ++ m9t11_06_od2_g0_boxes_c1
private theorem m9t11_06_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t11_06_pPos m9t11_06_pNeg m9t11_06_pPosCol m9t11_06_pNegCol
      1032 1034 2810 2811 2000 2 48 1 2569 512
      2393 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t11_06_pPos m9t11_06_pNeg m9t11_06_pPosCol m9t11_06_pNegCol
      1032 1034 2810 2811 2000 2 48 1 2569 512
      2017 512 (m9t11_06_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_59 <|
  hr
private theorem m9t11_06_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t11_06_pPos m9t11_06_pNeg m9t11_06_pPosCol m9t11_06_pNegCol
      1032 1034 2810 2811 2000 2 48 1 2569 512
      2393 512 m9t11_06_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od2_g0_81 <|
  checkOddSegFast_nil (by decide)
private theorem m9t11_06_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t11_06_pPos m9t11_06_pNeg m9t11_06_pPosCol m9t11_06_pNegCol
      1032 1034 2810 2811 2000 2 48 1 2569 512
      2017 512 m9t11_06_od2_g0_boxes = true :=
  m9t11_06_od2_g0_ok_s0 <|
  m9t11_06_od2_g0_ok_last

private theorem m9t11_06_od2_g0 :
    OnRect 1032 1034 2810 2811 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t11_06_alpha 48 1 2
        2017 512 2569 512) :=
  m9t11_06_gOddSeg 2 2017 512 (by decide) 2569 512 (by decide)
    m9t11_06_od2_g0_boxes rfl m9t11_06_od2_g0_ok

private theorem m9t11_06_od3_g0_0 :
    m9t11_06_odBoxOk 3
      ⟨256, 257, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private def m9t11_06_od3_g0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 13, 1, true⟩]
private theorem m9t11_06_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t11_06_pPos m9t11_06_pNeg m9t11_06_pPosCol m9t11_06_pNegCol
      1032 1034 2810 2811 2000 3 48 1 257 64 256 64 m9t11_06_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9t11_06_od3_g0 :
    OnRect 1032 1034 2810 2811 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t11_06_alpha 48 1 3
        256 64 257 64) :=
  m9t11_06_gOddSeg 3 256 64 (by decide) 257 64 (by decide)
    m9t11_06_od3_g0_boxes rfl m9t11_06_od3_g0_ok

private theorem m9t11_06_od3_g1_0 :
    m9t11_06_odBoxOk 3
      ⟨4721, 4737, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od3_g1_1 :
    m9t11_06_odBoxOk 3
      ⟨4737, 4745, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od3_g1_2 :
    m9t11_06_odBoxOk 3
      ⟨4745, 4753, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od3_g1_3 :
    m9t11_06_odBoxOk 3
      ⟨4753, 4761, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od3_g1_4 :
    m9t11_06_odBoxOk 3
      ⟨4761, 4769, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od3_g1_5 :
    m9t11_06_odBoxOk 3
      ⟨4769, 4777, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od3_g1_6 :
    m9t11_06_odBoxOk 3
      ⟨4777, 4785, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od3_g1_7 :
    m9t11_06_odBoxOk 3
      ⟨4785, 4793, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od3_g1_8 :
    m9t11_06_odBoxOk 3
      ⟨4793, 4801, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od3_g1_9 :
    m9t11_06_odBoxOk 3
      ⟨4801, 4809, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od3_g1_10 :
    m9t11_06_odBoxOk 3
      ⟨4809, 4825, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od3_g1_11 :
    m9t11_06_odBoxOk 3
      ⟨4825, 4837, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od3_g1_12 :
    m9t11_06_odBoxOk 3
      ⟨4837, 4849, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t11_06_od3_g1_boxes : List OddFastBox :=
  [⟨4721, 4737, 1024, 44, 14, 1, false⟩, ⟨4737, 4745, 1024, 44, 12, 1, false⟩,
   ⟨4745, 4753, 1024, 44, 13, 1, false⟩, ⟨4753, 4761, 1024, 44, 13, 1, false⟩,
   ⟨4761, 4769, 1024, 44, 13, 1, false⟩, ⟨4769, 4777, 1024, 44, 13, 1, false⟩,
   ⟨4777, 4785, 1024, 44, 13, 1, false⟩, ⟨4785, 4793, 1024, 44, 13, 1, false⟩,
   ⟨4793, 4801, 1024, 44, 13, 1, false⟩, ⟨4801, 4809, 1024, 44, 13, 1, false⟩,
   ⟨4809, 4825, 1024, 44, 14, 1, false⟩, ⟨4825, 4837, 1024, 44, 12, 1, false⟩,
   ⟨4837, 4849, 1024, 44, 12, 1, false⟩]
private theorem m9t11_06_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t11_06_pPos m9t11_06_pNeg m9t11_06_pPosCol m9t11_06_pNegCol
      1032 1034 2810 2811 2000 3 48 1 4849 1024 4721 1024 m9t11_06_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od3_g1_12 <|
  checkOddSegFast_nil (by decide)

private theorem m9t11_06_od3_g1 :
    OnRect 1032 1034 2810 2811 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t11_06_alpha 48 1 3
        4721 1024 4849 1024) :=
  m9t11_06_gOddSeg 3 4721 1024 (by decide) 4849 1024 (by decide)
    m9t11_06_od3_g1_boxes rfl m9t11_06_od3_g1_ok

private theorem m9t11_06_od4_g0_0 :
    m9t11_06_odBoxOk 4
      ⟨6088, 6103, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od4_g0_1 :
    m9t11_06_odBoxOk 4
      ⟨6103, 6118, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od4_g0_2 :
    m9t11_06_odBoxOk 4
      ⟨6118, 6133, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od4_g0_3 :
    m9t11_06_odBoxOk 4
      ⟨6133, 6148, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od4_g0_4 :
    m9t11_06_odBoxOk 4
      ⟨6148, 6163, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od4_g0_5 :
    m9t11_06_odBoxOk 4
      ⟨6163, 6178, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od4_g0_6 :
    m9t11_06_odBoxOk 4
      ⟨6178, 6193, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od4_g0_7 :
    m9t11_06_odBoxOk 4
      ⟨6193, 6208, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od4_g0_8 :
    m9t11_06_odBoxOk 4
      ⟨6208, 6223, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od4_g0_9 :
    m9t11_06_odBoxOk 4
      ⟨6223, 6238, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od4_g0_10 :
    m9t11_06_odBoxOk 4
      ⟨6238, 6253, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od4_g0_11 :
    m9t11_06_odBoxOk 4
      ⟨6253, 6268, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od4_g0_12 :
    m9t11_06_odBoxOk 4
      ⟨6268, 6283, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od4_g0_13 :
    m9t11_06_odBoxOk 4
      ⟨6283, 6298, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od4_g0_14 :
    m9t11_06_odBoxOk 4
      ⟨6298, 6313, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od4_g0_15 :
    m9t11_06_odBoxOk 4
      ⟨6313, 6328, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t11_06_od4_g0_boxes : List OddFastBox :=
  [⟨6088, 6103, 1024, 43, 12, 1, false⟩, ⟨6103, 6118, 1024, 43, 13, 1, false⟩,
   ⟨6118, 6133, 1024, 43, 13, 1, false⟩, ⟨6133, 6148, 1024, 43, 13, 1, false⟩,
   ⟨6148, 6163, 1024, 42, 13, 1, false⟩, ⟨6163, 6178, 1024, 42, 13, 1, false⟩,
   ⟨6178, 6193, 1024, 42, 13, 1, false⟩, ⟨6193, 6208, 1024, 42, 13, 1, false⟩,
   ⟨6208, 6223, 1024, 42, 13, 1, false⟩, ⟨6223, 6238, 1024, 42, 13, 1, false⟩,
   ⟨6238, 6253, 1024, 42, 13, 1, false⟩, ⟨6253, 6268, 1024, 42, 13, 1, false⟩,
   ⟨6268, 6283, 1024, 42, 12, 1, false⟩, ⟨6283, 6298, 1024, 42, 12, 1, false⟩,
   ⟨6298, 6313, 1024, 42, 12, 1, false⟩, ⟨6313, 6328, 1024, 42, 12, 1, false⟩]
private theorem m9t11_06_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t11_06_pPos m9t11_06_pNeg m9t11_06_pPosCol m9t11_06_pNegCol
      1032 1034 2810 2811 2000 4 48 1 6328 1024 6088 1024 m9t11_06_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od4_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m9t11_06_od4_g0 :
    OnRect 1032 1034 2810 2811 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t11_06_alpha 48 1 4
        6088 1024 6328 1024) :=
  m9t11_06_gOddSeg 4 6088 1024 (by decide) 6328 1024 (by decide)
    m9t11_06_od4_g0_boxes rfl m9t11_06_od4_g0_ok

private theorem m9t11_06_od5_g0_0 :
    m9t11_06_odBoxOk 5
      ⟨6829, 6845, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od5_g0_1 :
    m9t11_06_odBoxOk 5
      ⟨6845, 6861, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od5_g0_2 :
    m9t11_06_odBoxOk 5
      ⟨6861, 6877, 1024, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od5_g0_3 :
    m9t11_06_odBoxOk 5
      ⟨6877, 6885, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od5_g0_4 :
    m9t11_06_odBoxOk 5
      ⟨6885, 6901, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od5_g0_5 :
    m9t11_06_odBoxOk 5
      ⟨6901, 6917, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od5_g0_6 :
    m9t11_06_odBoxOk 5
      ⟨6917, 6933, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od5_g0_7 :
    m9t11_06_odBoxOk 5
      ⟨6933, 6945, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_06_od5_g0_8 :
    m9t11_06_odBoxOk 5
      ⟨6945, 6957, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t11_06_od5_g0_boxes : List OddFastBox :=
  [⟨6829, 6845, 1024, 42, 14, 1, false⟩, ⟨6845, 6861, 1024, 42, 15, 1, false⟩,
   ⟨6861, 6877, 1024, 42, 17, 1, false⟩, ⟨6877, 6885, 1024, 42, 12, 1, false⟩,
   ⟨6885, 6901, 1024, 42, 16, 1, false⟩, ⟨6901, 6917, 1024, 42, 15, 1, false⟩,
   ⟨6917, 6933, 1024, 42, 14, 1, false⟩, ⟨6933, 6945, 1024, 42, 12, 1, false⟩,
   ⟨6945, 6957, 1024, 42, 12, 1, false⟩]
private theorem m9t11_06_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t11_06_pPos m9t11_06_pNeg m9t11_06_pPosCol m9t11_06_pNegCol
      1032 1034 2810 2811 2000 5 48 1 6957 1024 6829 1024 m9t11_06_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t11_06_od5_g0_8 <|
  checkOddSegFast_nil (by decide)

private theorem m9t11_06_od5_g0 :
    OnRect 1032 1034 2810 2811 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t11_06_alpha 48 1 5
        6829 1024 6957 1024) :=
  m9t11_06_gOddSeg 5 6829 1024 (by decide) 6957 1024 (by decide)
    m9t11_06_od5_g0_boxes rfl m9t11_06_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
