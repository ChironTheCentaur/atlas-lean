/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B26bCore

/-!
# Tile-level gap boxes for `m5b_26b` (windows the parent `pcp076` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m5b_26b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m5b_26b_m11 m5b_26b_m12 m5b_26b_m22
      m5b_26b_m11Col m5b_26b_m12Col m5b_26b_m22Col
      m5b_26b_hsI m5b_26b_hσI m5b_26b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1021 1024 2565 2570 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_26b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_26b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m5b_26b_m11 m5b_26b_m12 m5b_26b_m22
    m5b_26b_m11Col m5b_26b_m12Col m5b_26b_m22Col
    (by decide) (by decide) (by decide) m5b_26b_mat_ok
    m5b_26b_m11Col_ok m5b_26b_m12Col_ok m5b_26b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m5b_26b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m5b_26b_pPos m5b_26b_pNeg
      m5b_26b_pPosCol m5b_26b_pNegCol
      1021 1024 2565 2570 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1021 1024 2565 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_26b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m5b_26b_δ0I.Mem s35_scale
      (((2565 + 2570 - (1021 + 1024) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m5b_26b_hδI.Mem s35_scale
      (((2570 - 2565 + (1024 - 1021) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_26b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_26b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m5b_26b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m5b_26b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_26b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m5b_26b_psi_ok
    m5b_26b_pPosCol_ok m5b_26b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m5b_26b_od2_g0_0 :
    m5b_26b_odBoxOk 2
      ⟨1727, 1759, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_1 :
    m5b_26b_odBoxOk 2
      ⟨1759, 1791, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_2 :
    m5b_26b_odBoxOk 2
      ⟨1791, 1823, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_3 :
    m5b_26b_odBoxOk 2
      ⟨1823, 1839, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_4 :
    m5b_26b_odBoxOk 2
      ⟨1839, 1855, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_5 :
    m5b_26b_odBoxOk 2
      ⟨1855, 1871, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_6 :
    m5b_26b_odBoxOk 2
      ⟨1871, 1887, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_7 :
    m5b_26b_odBoxOk 2
      ⟨1887, 1903, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_8 :
    m5b_26b_odBoxOk 2
      ⟨1903, 1919, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_9 :
    m5b_26b_odBoxOk 2
      ⟨1919, 1935, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_10 :
    m5b_26b_odBoxOk 2
      ⟨1935, 1951, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_11 :
    m5b_26b_odBoxOk 2
      ⟨1951, 1967, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_12 :
    m5b_26b_odBoxOk 2
      ⟨1967, 1983, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_13 :
    m5b_26b_odBoxOk 2
      ⟨1983, 1999, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_14 :
    m5b_26b_odBoxOk 2
      ⟨1999, 2015, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_15 :
    m5b_26b_odBoxOk 2
      ⟨2015, 2031, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_16 :
    m5b_26b_odBoxOk 2
      ⟨2031, 2047, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_17 :
    m5b_26b_odBoxOk 2
      ⟨2047, 2063, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_18 :
    m5b_26b_odBoxOk 2
      ⟨2063, 2079, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_19 :
    m5b_26b_odBoxOk 2
      ⟨2079, 2095, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_20 :
    m5b_26b_odBoxOk 2
      ⟨2095, 2111, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_21 :
    m5b_26b_odBoxOk 2
      ⟨2111, 2127, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_22 :
    m5b_26b_odBoxOk 2
      ⟨2127, 2143, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_23 :
    m5b_26b_odBoxOk 2
      ⟨2143, 2159, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_24 :
    m5b_26b_odBoxOk 2
      ⟨2159, 2175, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_25 :
    m5b_26b_odBoxOk 2
      ⟨2175, 2191, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_26 :
    m5b_26b_odBoxOk 2
      ⟨2191, 2207, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_27 :
    m5b_26b_odBoxOk 2
      ⟨2207, 2223, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_28 :
    m5b_26b_odBoxOk 2
      ⟨2223, 2239, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_29 :
    m5b_26b_odBoxOk 2
      ⟨2239, 2247, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_30 :
    m5b_26b_odBoxOk 2
      ⟨2247, 2255, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_31 :
    m5b_26b_odBoxOk 2
      ⟨2255, 2263, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_32 :
    m5b_26b_odBoxOk 2
      ⟨2263, 2271, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_33 :
    m5b_26b_odBoxOk 2
      ⟨2271, 2279, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_34 :
    m5b_26b_odBoxOk 2
      ⟨2279, 2287, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_35 :
    m5b_26b_odBoxOk 2
      ⟨2287, 2295, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_36 :
    m5b_26b_odBoxOk 2
      ⟨2295, 2303, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_37 :
    m5b_26b_odBoxOk 2
      ⟨2303, 2311, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_38 :
    m5b_26b_odBoxOk 2
      ⟨2311, 2319, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_39 :
    m5b_26b_odBoxOk 2
      ⟨2319, 2327, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_40 :
    m5b_26b_odBoxOk 2
      ⟨2327, 2343, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_41 :
    m5b_26b_odBoxOk 2
      ⟨2343, 2359, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_42 :
    m5b_26b_odBoxOk 2
      ⟨2359, 2375, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_43 :
    m5b_26b_odBoxOk 2
      ⟨2375, 2391, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_44 :
    m5b_26b_odBoxOk 2
      ⟨2391, 2407, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_45 :
    m5b_26b_odBoxOk 2
      ⟨2407, 2423, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_46 :
    m5b_26b_odBoxOk 2
      ⟨2423, 2439, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_47 :
    m5b_26b_odBoxOk 2
      ⟨2439, 2455, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_48 :
    m5b_26b_odBoxOk 2
      ⟨2455, 2471, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_49 :
    m5b_26b_odBoxOk 2
      ⟨2471, 2503, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od2_g0_50 :
    m5b_26b_odBoxOk 2
      ⟨2503, 2511, 512, 44, 9, 1, false⟩ = true := by
  decide +kernel
private def m5b_26b_od2_g0_boxes : List OddFastBox :=
  [⟨1727, 1759, 512, 45, 12, 1, true⟩, ⟨1759, 1791, 512, 45, 12, 1, true⟩,
   ⟨1791, 1823, 512, 45, 12, 1, true⟩, ⟨1823, 1839, 512, 45, 11, 1, false⟩,
   ⟨1839, 1855, 512, 45, 11, 1, false⟩, ⟨1855, 1871, 512, 45, 11, 1, false⟩,
   ⟨1871, 1887, 512, 45, 11, 1, false⟩, ⟨1887, 1903, 512, 45, 11, 1, false⟩,
   ⟨1903, 1919, 512, 45, 11, 1, false⟩, ⟨1919, 1935, 512, 45, 11, 1, false⟩,
   ⟨1935, 1951, 512, 45, 11, 1, false⟩, ⟨1951, 1967, 512, 45, 11, 1, false⟩,
   ⟨1967, 1983, 512, 45, 11, 1, false⟩, ⟨1983, 1999, 512, 45, 11, 1, false⟩,
   ⟨1999, 2015, 512, 45, 11, 1, false⟩, ⟨2015, 2031, 512, 45, 11, 1, false⟩,
   ⟨2031, 2047, 512, 45, 11, 1, false⟩, ⟨2047, 2063, 512, 45, 11, 1, false⟩,
   ⟨2063, 2079, 512, 44, 11, 1, false⟩, ⟨2079, 2095, 512, 44, 11, 1, false⟩,
   ⟨2095, 2111, 512, 44, 11, 1, false⟩, ⟨2111, 2127, 512, 44, 11, 1, false⟩,
   ⟨2127, 2143, 512, 44, 12, 1, false⟩, ⟨2143, 2159, 512, 44, 12, 1, false⟩,
   ⟨2159, 2175, 512, 44, 12, 1, false⟩, ⟨2175, 2191, 512, 44, 12, 1, false⟩,
   ⟨2191, 2207, 512, 44, 13, 1, false⟩, ⟨2207, 2223, 512, 44, 13, 1, false⟩,
   ⟨2223, 2239, 512, 44, 15, 1, false⟩, ⟨2239, 2247, 512, 44, 12, 1, false⟩,
   ⟨2247, 2255, 512, 44, 12, 1, false⟩, ⟨2255, 2263, 512, 44, 12, 1, false⟩,
   ⟨2263, 2271, 512, 44, 12, 1, false⟩, ⟨2271, 2279, 512, 44, 12, 1, false⟩,
   ⟨2279, 2287, 512, 44, 12, 1, false⟩, ⟨2287, 2295, 512, 44, 12, 1, false⟩,
   ⟨2295, 2303, 512, 44, 12, 1, false⟩, ⟨2303, 2311, 512, 44, 12, 1, false⟩,
   ⟨2311, 2319, 512, 44, 12, 1, false⟩, ⟨2319, 2327, 512, 44, 12, 1, false⟩,
   ⟨2327, 2343, 512, 44, 14, 1, false⟩, ⟨2343, 2359, 512, 44, 13, 1, false⟩,
   ⟨2359, 2375, 512, 44, 12, 1, false⟩, ⟨2375, 2391, 512, 44, 12, 1, false⟩,
   ⟨2391, 2407, 512, 44, 11, 1, false⟩, ⟨2407, 2423, 512, 44, 11, 1, false⟩,
   ⟨2423, 2439, 512, 44, 11, 1, false⟩, ⟨2439, 2455, 512, 44, 11, 1, false⟩,
   ⟨2455, 2471, 512, 44, 10, 1, false⟩, ⟨2471, 2503, 512, 44, 13, 1, false⟩,
   ⟨2503, 2511, 512, 44, 9, 1, false⟩]
private theorem m5b_26b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_26b_pPos m5b_26b_pNeg m5b_26b_pPosCol m5b_26b_pNegCol
      1021 1024 2565 2570 2000 2 48 1 2511 512 1727 512 m5b_26b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od2_g0_50 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_26b_od2_g0 :
    OnRect 1021 1024 2565 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_26b_alpha 48 1 2
        1727 512 2511 512) :=
  m5b_26b_gOddSeg 2 1727 512 (by decide) 2511 512 (by decide)
    m5b_26b_od2_g0_boxes rfl m5b_26b_od2_g0_ok

private theorem m5b_26b_od3_g0_0 :
    m5b_26b_odBoxOk 3
      ⟨2107, 2139, 512, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_1 :
    m5b_26b_odBoxOk 3
      ⟨2139, 2155, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_2 :
    m5b_26b_odBoxOk 3
      ⟨2155, 2171, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_3 :
    m5b_26b_odBoxOk 3
      ⟨2171, 2187, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_4 :
    m5b_26b_odBoxOk 3
      ⟨2187, 2203, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_5 :
    m5b_26b_odBoxOk 3
      ⟨2203, 2219, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_6 :
    m5b_26b_odBoxOk 3
      ⟨2219, 2235, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_7 :
    m5b_26b_odBoxOk 3
      ⟨2235, 2251, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_8 :
    m5b_26b_odBoxOk 3
      ⟨2251, 2267, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_9 :
    m5b_26b_odBoxOk 3
      ⟨2267, 2283, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_10 :
    m5b_26b_odBoxOk 3
      ⟨2283, 2299, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_11 :
    m5b_26b_odBoxOk 3
      ⟨2299, 2315, 512, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_12 :
    m5b_26b_odBoxOk 3
      ⟨2315, 2323, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_13 :
    m5b_26b_odBoxOk 3
      ⟨2323, 2331, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_14 :
    m5b_26b_odBoxOk 3
      ⟨2331, 2339, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_15 :
    m5b_26b_odBoxOk 3
      ⟨2339, 2347, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_16 :
    m5b_26b_odBoxOk 3
      ⟨2347, 2355, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_17 :
    m5b_26b_odBoxOk 3
      ⟨2355, 2363, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_18 :
    m5b_26b_odBoxOk 3
      ⟨2363, 2371, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_19 :
    m5b_26b_odBoxOk 3
      ⟨2371, 2387, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_20 :
    m5b_26b_odBoxOk 3
      ⟨2387, 2403, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_21 :
    m5b_26b_odBoxOk 3
      ⟨2403, 2419, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_22 :
    m5b_26b_odBoxOk 3
      ⟨2419, 2435, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_23 :
    m5b_26b_odBoxOk 3
      ⟨2435, 2451, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_24 :
    m5b_26b_odBoxOk 3
      ⟨2451, 2467, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od3_g0_25 :
    m5b_26b_odBoxOk 3
      ⟨2467, 2491, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m5b_26b_od3_g0_boxes : List OddFastBox :=
  [⟨2107, 2139, 512, 44, 13, 4, true⟩, ⟨2139, 2155, 512, 44, 11, 1, true⟩,
   ⟨2155, 2171, 512, 44, 11, 1, true⟩, ⟨2171, 2187, 512, 44, 11, 1, true⟩,
   ⟨2187, 2203, 512, 44, 12, 1, true⟩, ⟨2203, 2219, 512, 44, 12, 1, true⟩,
   ⟨2219, 2235, 512, 44, 12, 1, true⟩, ⟨2235, 2251, 512, 44, 13, 1, true⟩,
   ⟨2251, 2267, 512, 44, 13, 1, true⟩, ⟨2267, 2283, 512, 44, 14, 1, true⟩,
   ⟨2283, 2299, 512, 44, 14, 1, true⟩, ⟨2299, 2315, 512, 44, 15, 1, true⟩,
   ⟨2315, 2323, 512, 44, 12, 1, false⟩, ⟨2323, 2331, 512, 44, 12, 1, false⟩,
   ⟨2331, 2339, 512, 44, 12, 1, false⟩, ⟨2339, 2347, 512, 44, 12, 1, false⟩,
   ⟨2347, 2355, 512, 44, 12, 1, false⟩, ⟨2355, 2363, 512, 44, 12, 1, false⟩,
   ⟨2363, 2371, 512, 44, 11, 1, false⟩, ⟨2371, 2387, 512, 44, 14, 1, false⟩,
   ⟨2387, 2403, 512, 44, 12, 1, false⟩, ⟨2403, 2419, 512, 44, 12, 1, false⟩,
   ⟨2419, 2435, 512, 44, 11, 1, false⟩, ⟨2435, 2451, 512, 44, 11, 1, false⟩,
   ⟨2451, 2467, 512, 44, 11, 1, false⟩, ⟨2467, 2491, 512, 44, 11, 1, false⟩]
private theorem m5b_26b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_26b_pPos m5b_26b_pNeg m5b_26b_pPosCol m5b_26b_pNegCol
      1021 1024 2565 2570 2000 3 48 1 2491 512 2107 512 m5b_26b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od3_g0_25 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_26b_od3_g0 :
    OnRect 1021 1024 2565 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_26b_alpha 48 1 3
        2107 512 2491 512) :=
  m5b_26b_gOddSeg 3 2107 512 (by decide) 2491 512 (by decide)
    m5b_26b_od3_g0_boxes rfl m5b_26b_od3_g0_ok

private theorem m5b_26b_od4_g0_0 :
    m5b_26b_odBoxOk 4
      ⟨6069, 6101, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_g0_1 :
    m5b_26b_odBoxOk 4
      ⟨6101, 6133, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_g0_2 :
    m5b_26b_odBoxOk 4
      ⟨6133, 6149, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_g0_3 :
    m5b_26b_odBoxOk 4
      ⟨6149, 6165, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_g0_4 :
    m5b_26b_odBoxOk 4
      ⟨6165, 6181, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_g0_5 :
    m5b_26b_odBoxOk 4
      ⟨6181, 6197, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_g0_6 :
    m5b_26b_odBoxOk 4
      ⟨6197, 6213, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_g0_7 :
    m5b_26b_odBoxOk 4
      ⟨6213, 6229, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_g0_8 :
    m5b_26b_odBoxOk 4
      ⟨6229, 6245, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_g0_9 :
    m5b_26b_odBoxOk 4
      ⟨6245, 6277, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_g0_10 :
    m5b_26b_odBoxOk 4
      ⟨6277, 6301, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_g0_11 :
    m5b_26b_odBoxOk 4
      ⟨6301, 6325, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_26b_od4_g0_boxes : List OddFastBox :=
  [⟨6069, 6101, 1024, 43, 11, 1, false⟩, ⟨6101, 6133, 1024, 43, 12, 1, false⟩,
   ⟨6133, 6149, 1024, 43, 11, 1, false⟩, ⟨6149, 6165, 1024, 42, 11, 1, false⟩,
   ⟨6165, 6181, 1024, 42, 12, 1, false⟩, ⟨6181, 6197, 1024, 42, 12, 1, false⟩,
   ⟨6197, 6213, 1024, 42, 12, 1, false⟩, ⟨6213, 6229, 1024, 42, 12, 1, false⟩,
   ⟨6229, 6245, 1024, 42, 12, 1, false⟩, ⟨6245, 6277, 1024, 42, 13, 1, false⟩,
   ⟨6277, 6301, 1024, 42, 11, 1, false⟩, ⟨6301, 6325, 1024, 42, 10, 1, false⟩]
private theorem m5b_26b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_26b_pPos m5b_26b_pNeg m5b_26b_pPosCol m5b_26b_pNegCol
      1021 1024 2565 2570 2000 4 48 1 6325 1024 6069 1024 m5b_26b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od4_g0_11 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_26b_od4_g0 :
    OnRect 1021 1024 2565 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_26b_alpha 48 1 4
        6069 1024 6325 1024) :=
  m5b_26b_gOddSeg 4 6069 1024 (by decide) 6325 1024 (by decide)
    m5b_26b_od4_g0_boxes rfl m5b_26b_od4_g0_ok

private theorem m5b_26b_od5_g0_0 :
    m5b_26b_odBoxOk 5
      ⟨6852, 6873, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od5_g0_1 :
    m5b_26b_odBoxOk 5
      ⟨6873, 6894, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od5_g0_2 :
    m5b_26b_odBoxOk 5
      ⟨6894, 6915, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od5_g0_3 :
    m5b_26b_odBoxOk 5
      ⟨6915, 6936, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od5_g0_4 :
    m5b_26b_odBoxOk 5
      ⟨6936, 6957, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od5_g0_5 :
    m5b_26b_odBoxOk 5
      ⟨6957, 6978, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od5_g0_6 :
    m5b_26b_odBoxOk 5
      ⟨6978, 6999, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od5_g0_7 :
    m5b_26b_odBoxOk 5
      ⟨6999, 7020, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od5_g0_8 :
    m5b_26b_odBoxOk 5
      ⟨7020, 7041, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od5_g0_9 :
    m5b_26b_odBoxOk 5
      ⟨7041, 7062, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od5_g0_10 :
    m5b_26b_odBoxOk 5
      ⟨7062, 7083, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od5_g0_11 :
    m5b_26b_odBoxOk 5
      ⟨7083, 7104, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od5_g0_12 :
    m5b_26b_odBoxOk 5
      ⟨7104, 7125, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od5_g0_13 :
    m5b_26b_odBoxOk 5
      ⟨7125, 7146, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od5_g0_14 :
    m5b_26b_odBoxOk 5
      ⟨7146, 7167, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od5_g0_15 :
    m5b_26b_odBoxOk 5
      ⟨7167, 7188, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_26b_od5_g0_boxes : List OddFastBox :=
  [⟨6852, 6873, 1024, 42, 10, 1, false⟩, ⟨6873, 6894, 1024, 42, 10, 1, false⟩,
   ⟨6894, 6915, 1024, 42, 10, 1, false⟩, ⟨6915, 6936, 1024, 42, 10, 1, false⟩,
   ⟨6936, 6957, 1024, 42, 10, 1, false⟩, ⟨6957, 6978, 1024, 42, 10, 1, false⟩,
   ⟨6978, 6999, 1024, 42, 10, 1, false⟩, ⟨6999, 7020, 1024, 42, 10, 1, false⟩,
   ⟨7020, 7041, 1024, 42, 10, 1, false⟩, ⟨7041, 7062, 1024, 42, 10, 1, false⟩,
   ⟨7062, 7083, 1024, 42, 10, 1, false⟩, ⟨7083, 7104, 1024, 42, 10, 1, false⟩,
   ⟨7104, 7125, 1024, 42, 10, 1, false⟩, ⟨7125, 7146, 1024, 42, 10, 1, false⟩,
   ⟨7146, 7167, 1024, 42, 10, 1, false⟩, ⟨7167, 7188, 1024, 42, 10, 1, false⟩]
private theorem m5b_26b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_26b_pPos m5b_26b_pNeg m5b_26b_pPosCol m5b_26b_pNegCol
      1021 1024 2565 2570 2000 5 48 1 7188 1024 6852 1024 m5b_26b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_26b_od5_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_26b_od5_g0 :
    OnRect 1021 1024 2565 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_26b_alpha 48 1 5
        6852 1024 7188 1024) :=
  m5b_26b_gOddSeg 5 6852 1024 (by decide) 7188 1024 (by decide)
    m5b_26b_od5_g0_boxes rfl m5b_26b_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
