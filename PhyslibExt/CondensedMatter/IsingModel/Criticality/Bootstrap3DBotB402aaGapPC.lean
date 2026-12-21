/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB402aaCore

/-!
# Tile-level gap boxes for `b4_02aa` (windows the parent `pcp048` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b4_02aa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b4_02aa_m11 b4_02aa_m12 b4_02aa_m22
      b4_02aa_m11Col b4_02aa_m12Col b4_02aa_m22Col
      b4_02aa_hsI b4_02aa_hσI b4_02aa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5177 13300 13325 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b4_02aa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b4_02aa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b4_02aa_m11 b4_02aa_m12 b4_02aa_m22
    b4_02aa_m11Col b4_02aa_m12Col b4_02aa_m22Col
    (by decide) (by decide) (by decide) b4_02aa_mat_ok
    b4_02aa_m11Col_ok b4_02aa_m12Col_ok b4_02aa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b4_02aa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b4_02aa_pPos b4_02aa_pNeg
      b4_02aa_pPosCol b4_02aa_pNegCol
      5170 5177 13300 13325 10000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5177 13300 13325 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_02aa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b4_02aa_δ0I.Mem s35_scale
      (((13300 + 13325 - (5170 + 5177) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b4_02aa_hδI.Mem s35_scale
      (((13325 - 13300 + (5177 - 5170) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b4_02aa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b4_02aa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b4_02aa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b4_02aa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b4_02aa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b4_02aa_psi_ok
    b4_02aa_pPosCol_ok b4_02aa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b4_02aa_od0_g0_0 :
    b4_02aa_odBoxOk 0
      ⟨192, 195, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def b4_02aa_od0_g0_boxes : List OddFastBox :=
  [⟨192, 195, 64, 45, 11, 1, false⟩]
private theorem b4_02aa_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_02aa_pPos b4_02aa_pNeg b4_02aa_pPosCol b4_02aa_pNegCol
      5170 5177 13300 13325 10000 0 48 1 195 64 192 64 b4_02aa_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b4_02aa_od0_g0 :
    OnRect 5170 5177 13300 13325 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_02aa_alpha 48 1 0
        192 64 195 64) :=
  b4_02aa_gOddSeg 0 192 64 (by decide) 195 64 (by decide)
    b4_02aa_od0_g0_boxes rfl b4_02aa_od0_g0_ok

private theorem b4_02aa_od1_g0_0 :
    b4_02aa_odBoxOk 1
      ⟨128, 129, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private def b4_02aa_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 12, 1, true⟩]
private theorem b4_02aa_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_02aa_pPos b4_02aa_pNeg b4_02aa_pPosCol b4_02aa_pNegCol
      5170 5177 13300 13325 10000 1 48 1 129 64 128 64 b4_02aa_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b4_02aa_od1_g0 :
    OnRect 5170 5177 13300 13325 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_02aa_alpha 48 1 1
        128 64 129 64) :=
  b4_02aa_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    b4_02aa_od1_g0_boxes rfl b4_02aa_od1_g0_ok

private theorem b4_02aa_od2_g0_0 :
    b4_02aa_odBoxOk 2
      ⟨1663, 1695, 512, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_1 :
    b4_02aa_odBoxOk 2
      ⟨1695, 1727, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_2 :
    b4_02aa_odBoxOk 2
      ⟨1727, 1759, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_3 :
    b4_02aa_odBoxOk 2
      ⟨1759, 1791, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_4 :
    b4_02aa_odBoxOk 2
      ⟨1791, 1823, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_5 :
    b4_02aa_odBoxOk 2
      ⟨1823, 1839, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_6 :
    b4_02aa_odBoxOk 2
      ⟨1839, 1855, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_7 :
    b4_02aa_odBoxOk 2
      ⟨1855, 1871, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_8 :
    b4_02aa_odBoxOk 2
      ⟨1871, 1887, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_9 :
    b4_02aa_odBoxOk 2
      ⟨1887, 1903, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_10 :
    b4_02aa_odBoxOk 2
      ⟨1903, 1919, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_11 :
    b4_02aa_odBoxOk 2
      ⟨1919, 1935, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_12 :
    b4_02aa_odBoxOk 2
      ⟨1935, 1951, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_13 :
    b4_02aa_odBoxOk 2
      ⟨1951, 1967, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_14 :
    b4_02aa_odBoxOk 2
      ⟨1967, 1983, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_15 :
    b4_02aa_odBoxOk 2
      ⟨1983, 1999, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_16 :
    b4_02aa_odBoxOk 2
      ⟨1999, 2015, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_17 :
    b4_02aa_odBoxOk 2
      ⟨2015, 2031, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_18 :
    b4_02aa_odBoxOk 2
      ⟨2031, 2047, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_19 :
    b4_02aa_odBoxOk 2
      ⟨2047, 2063, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_20 :
    b4_02aa_odBoxOk 2
      ⟨2063, 2079, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_21 :
    b4_02aa_odBoxOk 2
      ⟨2079, 2095, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_22 :
    b4_02aa_odBoxOk 2
      ⟨2095, 2111, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_23 :
    b4_02aa_odBoxOk 2
      ⟨2111, 2127, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_24 :
    b4_02aa_odBoxOk 2
      ⟨2127, 2143, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_25 :
    b4_02aa_odBoxOk 2
      ⟨2143, 2159, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_26 :
    b4_02aa_odBoxOk 2
      ⟨2159, 2175, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_27 :
    b4_02aa_odBoxOk 2
      ⟨2175, 2191, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_28 :
    b4_02aa_odBoxOk 2
      ⟨2191, 2207, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_29 :
    b4_02aa_odBoxOk 2
      ⟨2207, 2223, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_30 :
    b4_02aa_odBoxOk 2
      ⟨2223, 2239, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_31 :
    b4_02aa_odBoxOk 2
      ⟨2239, 2255, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_32 :
    b4_02aa_odBoxOk 2
      ⟨2255, 2271, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_33 :
    b4_02aa_odBoxOk 2
      ⟨2271, 2287, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_34 :
    b4_02aa_odBoxOk 2
      ⟨2287, 2303, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_35 :
    b4_02aa_odBoxOk 2
      ⟨2303, 2319, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_36 :
    b4_02aa_odBoxOk 2
      ⟨2319, 2335, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_37 :
    b4_02aa_odBoxOk 2
      ⟨2335, 2351, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_38 :
    b4_02aa_odBoxOk 2
      ⟨2351, 2367, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_39 :
    b4_02aa_odBoxOk 2
      ⟨2367, 2383, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_40 :
    b4_02aa_odBoxOk 2
      ⟨2383, 2399, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_41 :
    b4_02aa_odBoxOk 2
      ⟨2399, 2415, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_42 :
    b4_02aa_odBoxOk 2
      ⟨2415, 2431, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_43 :
    b4_02aa_odBoxOk 2
      ⟨2431, 2447, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_44 :
    b4_02aa_odBoxOk 2
      ⟨2447, 2463, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_45 :
    b4_02aa_odBoxOk 2
      ⟨2463, 2479, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_46 :
    b4_02aa_odBoxOk 2
      ⟨2479, 2495, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_47 :
    b4_02aa_odBoxOk 2
      ⟨2495, 2511, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_48 :
    b4_02aa_odBoxOk 2
      ⟨2511, 2527, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_49 :
    b4_02aa_odBoxOk 2
      ⟨2527, 2543, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_50 :
    b4_02aa_odBoxOk 2
      ⟨2543, 2559, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_51 :
    b4_02aa_odBoxOk 2
      ⟨2559, 2575, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_52 :
    b4_02aa_odBoxOk 2
      ⟨2575, 2591, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_53 :
    b4_02aa_odBoxOk 2
      ⟨2591, 2607, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_54 :
    b4_02aa_odBoxOk 2
      ⟨2607, 2623, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_55 :
    b4_02aa_odBoxOk 2
      ⟨2623, 2639, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_56 :
    b4_02aa_odBoxOk 2
      ⟨2639, 2671, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_57 :
    b4_02aa_odBoxOk 2
      ⟨2671, 2703, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_58 :
    b4_02aa_odBoxOk 2
      ⟨2703, 2723, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od2_g0_59 :
    b4_02aa_odBoxOk 2
      ⟨2723, 2743, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private def b4_02aa_od2_g0_boxes : List OddFastBox :=
  [⟨1663, 1695, 512, 45, 11, 1, true⟩, ⟨1695, 1727, 512, 45, 12, 1, true⟩,
   ⟨1727, 1759, 512, 45, 12, 1, true⟩, ⟨1759, 1791, 512, 45, 13, 1, true⟩,
   ⟨1791, 1823, 512, 45, 13, 1, true⟩, ⟨1823, 1839, 512, 45, 11, 1, false⟩,
   ⟨1839, 1855, 512, 45, 11, 1, false⟩, ⟨1855, 1871, 512, 45, 11, 1, false⟩,
   ⟨1871, 1887, 512, 45, 11, 1, false⟩, ⟨1887, 1903, 512, 45, 11, 1, false⟩,
   ⟨1903, 1919, 512, 45, 11, 1, false⟩, ⟨1919, 1935, 512, 45, 11, 1, false⟩,
   ⟨1935, 1951, 512, 45, 11, 1, false⟩, ⟨1951, 1967, 512, 45, 11, 1, false⟩,
   ⟨1967, 1983, 512, 45, 11, 1, false⟩, ⟨1983, 1999, 512, 45, 11, 1, false⟩,
   ⟨1999, 2015, 512, 45, 11, 1, false⟩, ⟨2015, 2031, 512, 45, 11, 1, false⟩,
   ⟨2031, 2047, 512, 45, 11, 1, false⟩, ⟨2047, 2063, 512, 45, 11, 1, false⟩,
   ⟨2063, 2079, 512, 44, 11, 1, false⟩, ⟨2079, 2095, 512, 44, 11, 1, false⟩,
   ⟨2095, 2111, 512, 44, 11, 1, false⟩, ⟨2111, 2127, 512, 44, 11, 1, false⟩,
   ⟨2127, 2143, 512, 44, 11, 1, false⟩, ⟨2143, 2159, 512, 44, 11, 1, false⟩,
   ⟨2159, 2175, 512, 44, 11, 1, false⟩, ⟨2175, 2191, 512, 44, 11, 1, false⟩,
   ⟨2191, 2207, 512, 44, 11, 1, false⟩, ⟨2207, 2223, 512, 44, 11, 1, false⟩,
   ⟨2223, 2239, 512, 44, 11, 1, false⟩, ⟨2239, 2255, 512, 44, 11, 1, false⟩,
   ⟨2255, 2271, 512, 44, 11, 1, false⟩, ⟨2271, 2287, 512, 44, 11, 1, false⟩,
   ⟨2287, 2303, 512, 44, 11, 1, false⟩, ⟨2303, 2319, 512, 44, 11, 1, false⟩,
   ⟨2319, 2335, 512, 44, 11, 1, false⟩, ⟨2335, 2351, 512, 44, 11, 1, false⟩,
   ⟨2351, 2367, 512, 44, 11, 1, false⟩, ⟨2367, 2383, 512, 44, 11, 1, false⟩,
   ⟨2383, 2399, 512, 44, 11, 1, false⟩, ⟨2399, 2415, 512, 44, 11, 1, false⟩,
   ⟨2415, 2431, 512, 44, 11, 1, false⟩, ⟨2431, 2447, 512, 44, 11, 1, false⟩,
   ⟨2447, 2463, 512, 44, 10, 1, false⟩, ⟨2463, 2479, 512, 44, 10, 1, false⟩,
   ⟨2479, 2495, 512, 44, 10, 1, false⟩, ⟨2495, 2511, 512, 44, 10, 1, false⟩,
   ⟨2511, 2527, 512, 44, 10, 1, false⟩, ⟨2527, 2543, 512, 44, 10, 1, false⟩,
   ⟨2543, 2559, 512, 44, 10, 1, false⟩, ⟨2559, 2575, 512, 44, 10, 1, false⟩,
   ⟨2575, 2591, 512, 43, 10, 1, false⟩, ⟨2591, 2607, 512, 43, 10, 1, false⟩,
   ⟨2607, 2623, 512, 43, 9, 1, false⟩, ⟨2623, 2639, 512, 43, 9, 1, false⟩,
   ⟨2639, 2671, 512, 43, 13, 1, false⟩, ⟨2671, 2703, 512, 43, 12, 1, false⟩,
   ⟨2703, 2723, 512, 43, 9, 1, false⟩, ⟨2723, 2743, 512, 43, 9, 1, false⟩]
private theorem b4_02aa_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_02aa_pPos b4_02aa_pNeg b4_02aa_pPosCol b4_02aa_pNegCol
      5170 5177 13300 13325 10000 2 48 1 2743 512 1663 512 b4_02aa_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od2_g0_59 <|
  checkOddSegFast_nil (by decide)

private theorem b4_02aa_od2_g0 :
    OnRect 5170 5177 13300 13325 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_02aa_alpha 48 1 2
        1663 512 2743 512) :=
  b4_02aa_gOddSeg 2 1663 512 (by decide) 2743 512 (by decide)
    b4_02aa_od2_g0_boxes rfl b4_02aa_od2_g0_ok

private theorem b4_02aa_od3_g0_0 :
    b4_02aa_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_1 :
    b4_02aa_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_2 :
    b4_02aa_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_3 :
    b4_02aa_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_4 :
    b4_02aa_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_5 :
    b4_02aa_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_6 :
    b4_02aa_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_7 :
    b4_02aa_odBoxOk 3
      ⟨135, 136, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_8 :
    b4_02aa_odBoxOk 3
      ⟨272, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_9 :
    b4_02aa_odBoxOk 3
      ⟨273, 274, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_10 :
    b4_02aa_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_11 :
    b4_02aa_odBoxOk 3
      ⟨275, 276, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_12 :
    b4_02aa_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_13 :
    b4_02aa_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_14 :
    b4_02aa_odBoxOk 3
      ⟨278, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_15 :
    b4_02aa_odBoxOk 3
      ⟨279, 280, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_16 :
    b4_02aa_odBoxOk 3
      ⟨280, 281, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_17 :
    b4_02aa_odBoxOk 3
      ⟨281, 282, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_18 :
    b4_02aa_odBoxOk 3
      ⟨282, 283, 64, 44, 19, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_19 :
    b4_02aa_odBoxOk 3
      ⟨283, 284, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_20 :
    b4_02aa_odBoxOk 3
      ⟨284, 285, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_21 :
    b4_02aa_odBoxOk 3
      ⟨285, 286, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_22 :
    b4_02aa_odBoxOk 3
      ⟨286, 287, 64, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_23 :
    b4_02aa_odBoxOk 3
      ⟨287, 288, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_24 :
    b4_02aa_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_25 :
    b4_02aa_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_26 :
    b4_02aa_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_27 :
    b4_02aa_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_28 :
    b4_02aa_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_29 :
    b4_02aa_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_30 :
    b4_02aa_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_31 :
    b4_02aa_odBoxOk 3
      ⟨583, 585, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_32 :
    b4_02aa_odBoxOk 3
      ⟨585, 587, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_33 :
    b4_02aa_odBoxOk 3
      ⟨587, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_34 :
    b4_02aa_odBoxOk 3
      ⟨589, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_35 :
    b4_02aa_odBoxOk 3
      ⟨591, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_36 :
    b4_02aa_odBoxOk 3
      ⟨593, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_37 :
    b4_02aa_odBoxOk 3
      ⟨595, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_38 :
    b4_02aa_odBoxOk 3
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_39 :
    b4_02aa_odBoxOk 3
      ⟨599, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_40 :
    b4_02aa_odBoxOk 3
      ⟨601, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_41 :
    b4_02aa_odBoxOk 3
      ⟨603, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_42 :
    b4_02aa_odBoxOk 3
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_43 :
    b4_02aa_odBoxOk 3
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_44 :
    b4_02aa_odBoxOk 3
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_45 :
    b4_02aa_odBoxOk 3
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_46 :
    b4_02aa_odBoxOk 3
      ⟨613, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_47 :
    b4_02aa_odBoxOk 3
      ⟨615, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_48 :
    b4_02aa_odBoxOk 3
      ⟨617, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_49 :
    b4_02aa_odBoxOk 3
      ⟨619, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_50 :
    b4_02aa_odBoxOk 3
      ⟨621, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_51 :
    b4_02aa_odBoxOk 3
      ⟨623, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_52 :
    b4_02aa_odBoxOk 3
      ⟨625, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_53 :
    b4_02aa_odBoxOk 3
      ⟨627, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_54 :
    b4_02aa_odBoxOk 3
      ⟨629, 633, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_55 :
    b4_02aa_odBoxOk 3
      ⟨633, 637, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_56 :
    b4_02aa_odBoxOk 3
      ⟨637, 641, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_57 :
    b4_02aa_odBoxOk 3
      ⟨641, 645, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_58 :
    b4_02aa_odBoxOk 3
      ⟨645, 649, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_59 :
    b4_02aa_odBoxOk 3
      ⟨649, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_60 :
    b4_02aa_odBoxOk 3
      ⟨653, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_61 :
    b4_02aa_odBoxOk 3
      ⟨657, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_62 :
    b4_02aa_odBoxOk 3
      ⟨661, 665, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_63 :
    b4_02aa_odBoxOk 3
      ⟨665, 669, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_64 :
    b4_02aa_odBoxOk 3
      ⟨669, 673, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_65 :
    b4_02aa_odBoxOk 3
      ⟨673, 677, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_66 :
    b4_02aa_odBoxOk 3
      ⟨677, 681, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_67 :
    b4_02aa_odBoxOk 3
      ⟨681, 685, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_68 :
    b4_02aa_odBoxOk 3
      ⟨685, 689, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_69 :
    b4_02aa_odBoxOk 3
      ⟨689, 693, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_70 :
    b4_02aa_odBoxOk 3
      ⟨693, 697, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_71 :
    b4_02aa_odBoxOk 3
      ⟨697, 701, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_72 :
    b4_02aa_odBoxOk 3
      ⟨701, 709, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_73 :
    b4_02aa_odBoxOk 3
      ⟨709, 717, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_74 :
    b4_02aa_odBoxOk 3
      ⟨1434, 1449, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od3_g0_75 :
    b4_02aa_odBoxOk 3
      ⟨1449, 1464, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def b4_02aa_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 12, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 14, 1, true⟩, ⟨135, 136, 32, 44, 15, 1, true⟩,
   ⟨272, 273, 64, 44, 13, 1, true⟩, ⟨273, 274, 64, 44, 13, 1, true⟩,
   ⟨274, 275, 64, 44, 13, 1, true⟩, ⟨275, 276, 64, 44, 14, 1, true⟩,
   ⟨276, 277, 64, 44, 14, 1, true⟩, ⟨277, 278, 64, 44, 14, 1, true⟩,
   ⟨278, 279, 64, 44, 14, 1, true⟩, ⟨279, 280, 64, 44, 15, 1, true⟩,
   ⟨280, 281, 64, 44, 15, 1, true⟩, ⟨281, 282, 64, 44, 16, 1, true⟩,
   ⟨282, 283, 64, 44, 19, 1, true⟩, ⟨283, 284, 64, 44, 15, 4, true⟩,
   ⟨284, 285, 64, 44, 15, 4, true⟩, ⟨285, 286, 64, 44, 15, 4, true⟩,
   ⟨286, 287, 64, 44, 17, 1, true⟩, ⟨287, 288, 64, 44, 16, 1, true⟩,
   ⟨576, 577, 128, 44, 14, 1, false⟩, ⟨577, 578, 128, 44, 14, 1, false⟩,
   ⟨578, 579, 128, 44, 14, 1, false⟩, ⟨579, 580, 128, 44, 14, 1, false⟩,
   ⟨580, 581, 128, 44, 14, 1, false⟩, ⟨581, 582, 128, 44, 13, 1, false⟩,
   ⟨582, 583, 128, 44, 13, 1, false⟩, ⟨583, 585, 128, 44, 16, 1, false⟩,
   ⟨585, 587, 128, 44, 15, 1, false⟩, ⟨587, 589, 128, 44, 14, 1, false⟩,
   ⟨589, 591, 128, 44, 14, 1, false⟩, ⟨591, 593, 128, 44, 14, 1, false⟩,
   ⟨593, 595, 128, 44, 13, 1, false⟩, ⟨595, 597, 128, 44, 13, 1, false⟩,
   ⟨597, 599, 128, 44, 13, 1, false⟩, ⟨599, 601, 128, 44, 13, 1, false⟩,
   ⟨601, 603, 128, 44, 13, 1, false⟩, ⟨603, 605, 128, 44, 13, 1, false⟩,
   ⟨605, 607, 128, 44, 13, 1, false⟩, ⟨607, 609, 128, 44, 12, 1, false⟩,
   ⟨609, 611, 128, 44, 12, 1, false⟩, ⟨611, 613, 128, 44, 12, 1, false⟩,
   ⟨613, 615, 128, 44, 12, 1, false⟩, ⟨615, 617, 128, 44, 12, 1, false⟩,
   ⟨617, 619, 128, 44, 12, 1, false⟩, ⟨619, 621, 128, 44, 12, 1, false⟩,
   ⟨621, 623, 128, 44, 12, 1, false⟩, ⟨623, 625, 128, 44, 12, 1, false⟩,
   ⟨625, 627, 128, 44, 12, 1, false⟩, ⟨627, 629, 128, 44, 12, 1, false⟩,
   ⟨629, 633, 128, 44, 15, 1, false⟩, ⟨633, 637, 128, 44, 14, 1, false⟩,
   ⟨637, 641, 128, 44, 13, 1, false⟩, ⟨641, 645, 128, 43, 13, 1, false⟩,
   ⟨645, 649, 128, 43, 13, 1, false⟩, ⟨649, 653, 128, 43, 12, 1, false⟩,
   ⟨653, 657, 128, 43, 12, 1, false⟩, ⟨657, 661, 128, 43, 12, 1, false⟩,
   ⟨661, 665, 128, 43, 12, 1, false⟩, ⟨665, 669, 128, 43, 12, 1, false⟩,
   ⟨669, 673, 128, 43, 11, 1, false⟩, ⟨673, 677, 128, 43, 11, 1, false⟩,
   ⟨677, 681, 128, 43, 11, 1, false⟩, ⟨681, 685, 128, 43, 11, 1, false⟩,
   ⟨685, 689, 128, 43, 11, 1, false⟩, ⟨689, 693, 128, 43, 10, 1, false⟩,
   ⟨693, 697, 128, 43, 10, 1, false⟩, ⟨697, 701, 128, 43, 10, 1, false⟩,
   ⟨701, 709, 128, 43, 12, 1, false⟩, ⟨709, 717, 128, 43, 11, 1, false⟩,
   ⟨1434, 1449, 256, 43, 10, 1, false⟩, ⟨1449, 1464, 256, 43, 10, 1, false⟩]
private theorem b4_02aa_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_02aa_pPos b4_02aa_pNeg b4_02aa_pPosCol b4_02aa_pNegCol
      5170 5177 13300 13325 10000 3 48 1 1464 256 128 32 b4_02aa_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od3_g0_75 <|
  checkOddSegFast_nil (by decide)

private theorem b4_02aa_od3_g0 :
    OnRect 5170 5177 13300 13325 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_02aa_alpha 48 1 3
        128 32 1464 256) :=
  b4_02aa_gOddSeg 3 128 32 (by decide) 1464 256 (by decide)
    b4_02aa_od3_g0_boxes rfl b4_02aa_od3_g0_ok

private theorem b4_02aa_od4_g0_0 :
    b4_02aa_odBoxOk 4
      ⟨5983, 6019, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_1 :
    b4_02aa_odBoxOk 4
      ⟨6019, 6055, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_2 :
    b4_02aa_odBoxOk 4
      ⟨6055, 6091, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_3 :
    b4_02aa_odBoxOk 4
      ⟨6091, 6127, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_4 :
    b4_02aa_odBoxOk 4
      ⟨6127, 6145, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_5 :
    b4_02aa_odBoxOk 4
      ⟨6145, 6163, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_6 :
    b4_02aa_odBoxOk 4
      ⟨6163, 6181, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_7 :
    b4_02aa_odBoxOk 4
      ⟨6181, 6199, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_8 :
    b4_02aa_odBoxOk 4
      ⟨6199, 6217, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_9 :
    b4_02aa_odBoxOk 4
      ⟨6217, 6235, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_10 :
    b4_02aa_odBoxOk 4
      ⟨6235, 6253, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_11 :
    b4_02aa_odBoxOk 4
      ⟨6253, 6271, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_12 :
    b4_02aa_odBoxOk 4
      ⟨6271, 6289, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_13 :
    b4_02aa_odBoxOk 4
      ⟨6289, 6307, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_14 :
    b4_02aa_odBoxOk 4
      ⟨6307, 6325, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_15 :
    b4_02aa_odBoxOk 4
      ⟨6325, 6343, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_16 :
    b4_02aa_odBoxOk 4
      ⟨6343, 6361, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_17 :
    b4_02aa_odBoxOk 4
      ⟨6361, 6379, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_18 :
    b4_02aa_odBoxOk 4
      ⟨6379, 6397, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_19 :
    b4_02aa_odBoxOk 4
      ⟨6397, 6415, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_20 :
    b4_02aa_odBoxOk 4
      ⟨6415, 6451, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_21 :
    b4_02aa_odBoxOk 4
      ⟨6451, 6487, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_22 :
    b4_02aa_odBoxOk 4
      ⟨6487, 6523, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od4_g0_23 :
    b4_02aa_odBoxOk 4
      ⟨6523, 6559, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def b4_02aa_od4_g0_boxes : List OddFastBox :=
  [⟨5983, 6019, 1024, 43, 10, 1, false⟩, ⟨6019, 6055, 1024, 43, 11, 1, false⟩,
   ⟨6055, 6091, 1024, 43, 11, 1, false⟩, ⟨6091, 6127, 1024, 43, 13, 1, false⟩,
   ⟨6127, 6145, 1024, 43, 11, 1, false⟩, ⟨6145, 6163, 1024, 42, 11, 1, false⟩,
   ⟨6163, 6181, 1024, 42, 11, 1, false⟩, ⟨6181, 6199, 1024, 42, 11, 1, false⟩,
   ⟨6199, 6217, 1024, 42, 12, 1, false⟩, ⟨6217, 6235, 1024, 42, 12, 1, false⟩,
   ⟨6235, 6253, 1024, 42, 12, 1, false⟩, ⟨6253, 6271, 1024, 42, 13, 1, false⟩,
   ⟨6271, 6289, 1024, 42, 13, 1, false⟩, ⟨6289, 6307, 1024, 42, 12, 1, false⟩,
   ⟨6307, 6325, 1024, 42, 12, 1, false⟩, ⟨6325, 6343, 1024, 42, 11, 1, false⟩,
   ⟨6343, 6361, 1024, 42, 11, 1, false⟩, ⟨6361, 6379, 1024, 42, 11, 1, false⟩,
   ⟨6379, 6397, 1024, 42, 11, 1, false⟩, ⟨6397, 6415, 1024, 42, 10, 1, false⟩,
   ⟨6415, 6451, 1024, 42, 13, 1, false⟩, ⟨6451, 6487, 1024, 42, 11, 1, false⟩,
   ⟨6487, 6523, 1024, 42, 11, 1, false⟩, ⟨6523, 6559, 1024, 42, 10, 1, false⟩]
private theorem b4_02aa_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_02aa_pPos b4_02aa_pNeg b4_02aa_pPosCol b4_02aa_pNegCol
      5170 5177 13300 13325 10000 4 48 1 6559 1024 5983 1024 b4_02aa_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od4_g0_23 <|
  checkOddSegFast_nil (by decide)

private theorem b4_02aa_od4_g0 :
    OnRect 5170 5177 13300 13325 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_02aa_alpha 48 1 4
        5983 1024 6559 1024) :=
  b4_02aa_gOddSeg 4 5983 1024 (by decide) 6559 1024 (by decide)
    b4_02aa_od4_g0_boxes rfl b4_02aa_od4_g0_ok

private theorem b4_02aa_od5_g0_0 :
    b4_02aa_odBoxOk 5
      ⟨6383, 6415, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_1 :
    b4_02aa_odBoxOk 5
      ⟨6415, 6447, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_2 :
    b4_02aa_odBoxOk 5
      ⟨6447, 6479, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_3 :
    b4_02aa_odBoxOk 5
      ⟨6479, 6511, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_4 :
    b4_02aa_odBoxOk 5
      ⟨6511, 6543, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_5 :
    b4_02aa_odBoxOk 5
      ⟨6543, 6575, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_6 :
    b4_02aa_odBoxOk 5
      ⟨6575, 6607, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_7 :
    b4_02aa_odBoxOk 5
      ⟨6607, 6639, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_8 :
    b4_02aa_odBoxOk 5
      ⟨6639, 6671, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_9 :
    b4_02aa_odBoxOk 5
      ⟨6671, 6687, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_10 :
    b4_02aa_odBoxOk 5
      ⟨6687, 6703, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_11 :
    b4_02aa_odBoxOk 5
      ⟨6703, 6719, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_12 :
    b4_02aa_odBoxOk 5
      ⟨6719, 6735, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_13 :
    b4_02aa_odBoxOk 5
      ⟨6735, 6751, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_14 :
    b4_02aa_odBoxOk 5
      ⟨6751, 6767, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_15 :
    b4_02aa_odBoxOk 5
      ⟨6767, 6783, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_16 :
    b4_02aa_odBoxOk 5
      ⟨6783, 6815, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_17 :
    b4_02aa_odBoxOk 5
      ⟨6815, 6847, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_18 :
    b4_02aa_odBoxOk 5
      ⟨6847, 6879, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_19 :
    b4_02aa_odBoxOk 5
      ⟨6879, 6911, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_20 :
    b4_02aa_odBoxOk 5
      ⟨6911, 6943, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_21 :
    b4_02aa_odBoxOk 5
      ⟨6943, 6975, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_22 :
    b4_02aa_odBoxOk 5
      ⟨6975, 7007, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_23 :
    b4_02aa_odBoxOk 5
      ⟨7007, 7039, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_24 :
    b4_02aa_odBoxOk 5
      ⟨7039, 7071, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_25 :
    b4_02aa_odBoxOk 5
      ⟨7071, 7103, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_26 :
    b4_02aa_odBoxOk 5
      ⟨7103, 7135, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_27 :
    b4_02aa_odBoxOk 5
      ⟨7135, 7167, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_28 :
    b4_02aa_odBoxOk 5
      ⟨7167, 7199, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_29 :
    b4_02aa_odBoxOk 5
      ⟨7199, 7231, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_30 :
    b4_02aa_odBoxOk 5
      ⟨7231, 7263, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_31 :
    b4_02aa_odBoxOk 5
      ⟨7263, 7295, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_32 :
    b4_02aa_odBoxOk 5
      ⟨7295, 7327, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_33 :
    b4_02aa_odBoxOk 5
      ⟨7327, 7359, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_34 :
    b4_02aa_odBoxOk 5
      ⟨7359, 7391, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_35 :
    b4_02aa_odBoxOk 5
      ⟨7391, 7423, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_36 :
    b4_02aa_odBoxOk 5
      ⟨7423, 7455, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_37 :
    b4_02aa_odBoxOk 5
      ⟨7455, 7487, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_38 :
    b4_02aa_odBoxOk 5
      ⟨7487, 7519, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_39 :
    b4_02aa_odBoxOk 5
      ⟨7519, 7551, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_40 :
    b4_02aa_odBoxOk 5
      ⟨7551, 7583, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_41 :
    b4_02aa_odBoxOk 5
      ⟨7583, 7615, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_42 :
    b4_02aa_odBoxOk 5
      ⟨7615, 7647, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_43 :
    b4_02aa_odBoxOk 5
      ⟨7647, 7679, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_44 :
    b4_02aa_odBoxOk 5
      ⟨7679, 7711, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_45 :
    b4_02aa_odBoxOk 5
      ⟨7711, 7743, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od5_g0_46 :
    b4_02aa_odBoxOk 5
      ⟨7743, 7791, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def b4_02aa_od5_g0_boxes : List OddFastBox :=
  [⟨6383, 6415, 1024, 42, 10, 1, true⟩, ⟨6415, 6447, 1024, 42, 11, 1, true⟩,
   ⟨6447, 6479, 1024, 42, 11, 1, true⟩, ⟨6479, 6511, 1024, 42, 12, 1, true⟩,
   ⟨6511, 6543, 1024, 42, 12, 1, true⟩, ⟨6543, 6575, 1024, 42, 12, 1, true⟩,
   ⟨6575, 6607, 1024, 42, 13, 1, true⟩, ⟨6607, 6639, 1024, 42, 13, 1, true⟩,
   ⟨6639, 6671, 1024, 42, 14, 1, true⟩, ⟨6671, 6687, 1024, 42, 11, 1, false⟩,
   ⟨6687, 6703, 1024, 42, 11, 1, false⟩, ⟨6703, 6719, 1024, 42, 11, 1, false⟩,
   ⟨6719, 6735, 1024, 42, 11, 1, false⟩, ⟨6735, 6751, 1024, 42, 11, 1, false⟩,
   ⟨6751, 6767, 1024, 42, 11, 1, false⟩, ⟨6767, 6783, 1024, 42, 11, 1, false⟩,
   ⟨6783, 6815, 1024, 42, 15, 1, false⟩, ⟨6815, 6847, 1024, 42, 13, 1, false⟩,
   ⟨6847, 6879, 1024, 42, 13, 1, false⟩, ⟨6879, 6911, 1024, 42, 12, 1, false⟩,
   ⟨6911, 6943, 1024, 42, 12, 1, false⟩, ⟨6943, 6975, 1024, 42, 12, 1, false⟩,
   ⟨6975, 7007, 1024, 42, 12, 1, false⟩, ⟨7007, 7039, 1024, 42, 12, 1, false⟩,
   ⟨7039, 7071, 1024, 42, 12, 1, false⟩, ⟨7071, 7103, 1024, 42, 12, 1, false⟩,
   ⟨7103, 7135, 1024, 42, 12, 1, false⟩, ⟨7135, 7167, 1024, 42, 12, 1, false⟩,
   ⟨7167, 7199, 1024, 42, 12, 1, false⟩, ⟨7199, 7231, 1024, 41, 12, 1, false⟩,
   ⟨7231, 7263, 1024, 41, 12, 1, false⟩, ⟨7263, 7295, 1024, 41, 12, 1, false⟩,
   ⟨7295, 7327, 1024, 41, 12, 1, false⟩, ⟨7327, 7359, 1024, 41, 12, 1, false⟩,
   ⟨7359, 7391, 1024, 41, 12, 1, false⟩, ⟨7391, 7423, 1024, 41, 11, 1, false⟩,
   ⟨7423, 7455, 1024, 41, 11, 1, false⟩, ⟨7455, 7487, 1024, 41, 11, 1, false⟩,
   ⟨7487, 7519, 1024, 41, 11, 1, false⟩, ⟨7519, 7551, 1024, 41, 11, 1, false⟩,
   ⟨7551, 7583, 1024, 41, 10, 1, false⟩, ⟨7583, 7615, 1024, 41, 10, 1, false⟩,
   ⟨7615, 7647, 1024, 41, 10, 1, false⟩, ⟨7647, 7679, 1024, 41, 10, 1, false⟩,
   ⟨7679, 7711, 1024, 41, 10, 1, false⟩, ⟨7711, 7743, 1024, 41, 10, 1, false⟩,
   ⟨7743, 7791, 1024, 41, 10, 1, false⟩]
private theorem b4_02aa_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_02aa_pPos b4_02aa_pNeg b4_02aa_pPosCol b4_02aa_pNegCol
      5170 5177 13300 13325 10000 5 48 1 7791 1024 6383 1024 b4_02aa_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od5_g0_46 <|
  checkOddSegFast_nil (by decide)

private theorem b4_02aa_od5_g0 :
    OnRect 5170 5177 13300 13325 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_02aa_alpha 48 1 5
        6383 1024 7791 1024) :=
  b4_02aa_gOddSeg 5 6383 1024 (by decide) 7791 1024 (by decide)
    b4_02aa_od5_g0_boxes rfl b4_02aa_od5_g0_ok

private theorem b4_02aa_od7_g0_0 :
    b4_02aa_odBoxOk 7
      ⟨8629, 8657, 1024, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od7_g0_1 :
    b4_02aa_odBoxOk 7
      ⟨8657, 8685, 1024, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od7_g0_2 :
    b4_02aa_odBoxOk 7
      ⟨8685, 8713, 1024, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_02aa_od7_g0_3 :
    b4_02aa_odBoxOk 7
      ⟨8713, 8741, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od7_g0_4 :
    b4_02aa_odBoxOk 7
      ⟨8741, 8769, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od7_g0_5 :
    b4_02aa_odBoxOk 7
      ⟨8769, 8797, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od7_g0_6 :
    b4_02aa_odBoxOk 7
      ⟨8797, 8825, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_02aa_od7_g0_7 :
    b4_02aa_odBoxOk 7
      ⟨8825, 8853, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private def b4_02aa_od7_g0_boxes : List OddFastBox :=
  [⟨8629, 8657, 1024, 40, 10, 1, true⟩, ⟨8657, 8685, 1024, 40, 11, 1, true⟩,
   ⟨8685, 8713, 1024, 40, 11, 1, true⟩, ⟨8713, 8741, 1024, 40, 12, 1, false⟩,
   ⟨8741, 8769, 1024, 40, 11, 1, false⟩, ⟨8769, 8797, 1024, 40, 11, 1, false⟩,
   ⟨8797, 8825, 1024, 40, 11, 1, false⟩, ⟨8825, 8853, 1024, 40, 10, 1, false⟩]
private theorem b4_02aa_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_02aa_pPos b4_02aa_pNeg b4_02aa_pPosCol b4_02aa_pNegCol
      5170 5177 13300 13325 10000 7 48 1 8853 1024 8629 1024 b4_02aa_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od7_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od7_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od7_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od7_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_02aa_od7_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b4_02aa_od7_g0 :
    OnRect 5170 5177 13300 13325 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_02aa_alpha 48 1 7
        8629 1024 8853 1024) :=
  b4_02aa_gOddSeg 7 8629 1024 (by decide) 8853 1024 (by decide)
    b4_02aa_od7_g0_boxes rfl b4_02aa_od7_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
