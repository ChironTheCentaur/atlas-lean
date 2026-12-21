/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B00aaCore

/-!
# Tile-level gap boxes for `b3b_00aa` (windows the parent `pcp069` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b3b_00aa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b3b_00aa_m11 b3b_00aa_m12 b3b_00aa_m22
      b3b_00aa_m11Col b3b_00aa_m12Col b3b_00aa_m22Col
      b3b_00aa_hsI b3b_00aa_hσI b3b_00aa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5184 12600 12615 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3b_00aa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3b_00aa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b3b_00aa_m11 b3b_00aa_m12 b3b_00aa_m22
    b3b_00aa_m11Col b3b_00aa_m12Col b3b_00aa_m22Col
    (by decide) (by decide) (by decide) b3b_00aa_mat_ok
    b3b_00aa_m11Col_ok b3b_00aa_m12Col_ok b3b_00aa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b3b_00aa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b3b_00aa_pPos b3b_00aa_pNeg
      b3b_00aa_pPosCol b3b_00aa_pNegCol
      5170 5184 12600 12615 10000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5184 12600 12615 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_00aa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b3b_00aa_δ0I.Mem s35_scale
      (((12600 + 12615 - (5170 + 5184) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b3b_00aa_hδI.Mem s35_scale
      (((12615 - 12600 + (5184 - 5170) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3b_00aa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3b_00aa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b3b_00aa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b3b_00aa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3b_00aa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b3b_00aa_psi_ok
    b3b_00aa_pPosCol_ok b3b_00aa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b3b_00aa_ev4_g0_0 :
    b3b_00aa_evBoxOk 4
      ⟨640, 641, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_g0_1 :
    b3b_00aa_evBoxOk 4
      ⟨641, 642, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private def b3b_00aa_ev4_g0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 7, 1⟩, ⟨641, 642, 128, 22, 5, 1⟩]
private theorem b3b_00aa_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b3b_00aa_m11 b3b_00aa_m12 b3b_00aa_m22
      b3b_00aa_m11Col b3b_00aa_m12Col b3b_00aa_m22Col
      b3b_00aa_hsI b3b_00aa_hσI b3b_00aa_heI
      4 48 1 642 128 640 128 b3b_00aa_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b3b_00aa_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_00aa_ev4_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem b3b_00aa_ev4_g0 :
    OnRect 5170 5184 12600 12615 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3b_00aa_alpha 48 1 4
        640 128 642 128) :=
  b3b_00aa_gEvenSeg 4 640 128 (by decide) 642 128 (by decide)
    b3b_00aa_ev4_g0_boxes rfl b3b_00aa_ev4_g0_ok

private theorem b3b_00aa_od0_g0_0 :
    b3b_00aa_odBoxOk 0
      ⟨192, 193, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private def b3b_00aa_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 9, 1, false⟩]
private theorem b3b_00aa_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_00aa_pPos b3b_00aa_pNeg b3b_00aa_pPosCol b3b_00aa_pNegCol
      5170 5184 12600 12615 10000 0 48 1 193 64 192 64 b3b_00aa_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_00aa_od0_g0 :
    OnRect 5170 5184 12600 12615 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_00aa_alpha 48 1 0
        192 64 193 64) :=
  b3b_00aa_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    b3b_00aa_od0_g0_boxes rfl b3b_00aa_od0_g0_ok

private theorem b3b_00aa_od1_g0_0 :
    b3b_00aa_odBoxOk 1
      ⟨128, 131, 64, 46, 13, 4, true⟩ = true := by
  decide +kernel
private def b3b_00aa_od1_g0_boxes : List OddFastBox :=
  [⟨128, 131, 64, 46, 13, 4, true⟩]
private theorem b3b_00aa_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_00aa_pPos b3b_00aa_pNeg b3b_00aa_pPosCol b3b_00aa_pNegCol
      5170 5184 12600 12615 10000 1 48 1 131 64 128 64 b3b_00aa_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_00aa_od1_g0 :
    OnRect 5170 5184 12600 12615 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_00aa_alpha 48 1 1
        128 64 131 64) :=
  b3b_00aa_gOddSeg 1 128 64 (by decide) 131 64 (by decide)
    b3b_00aa_od1_g0_boxes rfl b3b_00aa_od1_g0_ok

private theorem b3b_00aa_od2_g0_0 :
    b3b_00aa_odBoxOk 2
      ⟨1675, 1691, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_1 :
    b3b_00aa_odBoxOk 2
      ⟨1691, 1707, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_2 :
    b3b_00aa_odBoxOk 2
      ⟨1707, 1723, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_3 :
    b3b_00aa_odBoxOk 2
      ⟨1723, 1739, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_4 :
    b3b_00aa_odBoxOk 2
      ⟨1739, 1747, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_5 :
    b3b_00aa_odBoxOk 2
      ⟨1747, 1755, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_6 :
    b3b_00aa_odBoxOk 2
      ⟨1755, 1763, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_7 :
    b3b_00aa_odBoxOk 2
      ⟨1763, 1771, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_8 :
    b3b_00aa_odBoxOk 2
      ⟨1771, 1779, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_9 :
    b3b_00aa_odBoxOk 2
      ⟨1779, 1787, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_10 :
    b3b_00aa_odBoxOk 2
      ⟨1787, 1795, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_11 :
    b3b_00aa_odBoxOk 2
      ⟨1795, 1803, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_12 :
    b3b_00aa_odBoxOk 2
      ⟨1803, 1811, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_13 :
    b3b_00aa_odBoxOk 2
      ⟨1811, 1819, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_14 :
    b3b_00aa_odBoxOk 2
      ⟨1819, 1827, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_15 :
    b3b_00aa_odBoxOk 2
      ⟨1827, 1835, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_16 :
    b3b_00aa_odBoxOk 2
      ⟨1835, 1843, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_17 :
    b3b_00aa_odBoxOk 2
      ⟨1843, 1851, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_18 :
    b3b_00aa_odBoxOk 2
      ⟨1851, 1859, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_19 :
    b3b_00aa_odBoxOk 2
      ⟨1859, 1867, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_20 :
    b3b_00aa_odBoxOk 2
      ⟨1867, 1883, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_21 :
    b3b_00aa_odBoxOk 2
      ⟨1883, 1899, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_22 :
    b3b_00aa_odBoxOk 2
      ⟨1899, 1915, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_23 :
    b3b_00aa_odBoxOk 2
      ⟨1915, 1931, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_24 :
    b3b_00aa_odBoxOk 2
      ⟨1931, 1947, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_25 :
    b3b_00aa_odBoxOk 2
      ⟨1947, 1963, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_26 :
    b3b_00aa_odBoxOk 2
      ⟨1963, 1979, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_27 :
    b3b_00aa_odBoxOk 2
      ⟨1979, 1995, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_28 :
    b3b_00aa_odBoxOk 2
      ⟨1995, 2011, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_29 :
    b3b_00aa_odBoxOk 2
      ⟨2011, 2027, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_30 :
    b3b_00aa_odBoxOk 2
      ⟨2027, 2043, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_31 :
    b3b_00aa_odBoxOk 2
      ⟨2043, 2059, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_32 :
    b3b_00aa_odBoxOk 2
      ⟨2059, 2075, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_33 :
    b3b_00aa_odBoxOk 2
      ⟨2075, 2091, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_34 :
    b3b_00aa_odBoxOk 2
      ⟨2091, 2107, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_35 :
    b3b_00aa_odBoxOk 2
      ⟨2107, 2123, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_36 :
    b3b_00aa_odBoxOk 2
      ⟨2123, 2139, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_37 :
    b3b_00aa_odBoxOk 2
      ⟨2139, 2155, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_38 :
    b3b_00aa_odBoxOk 2
      ⟨2155, 2171, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_39 :
    b3b_00aa_odBoxOk 2
      ⟨2171, 2187, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_40 :
    b3b_00aa_odBoxOk 2
      ⟨2187, 2203, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_41 :
    b3b_00aa_odBoxOk 2
      ⟨2203, 2219, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_42 :
    b3b_00aa_odBoxOk 2
      ⟨2219, 2235, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_43 :
    b3b_00aa_odBoxOk 2
      ⟨2235, 2251, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_44 :
    b3b_00aa_odBoxOk 2
      ⟨2251, 2267, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_45 :
    b3b_00aa_odBoxOk 2
      ⟨2267, 2283, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_46 :
    b3b_00aa_odBoxOk 2
      ⟨2283, 2299, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_47 :
    b3b_00aa_odBoxOk 2
      ⟨2299, 2315, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_48 :
    b3b_00aa_odBoxOk 2
      ⟨2315, 2331, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_49 :
    b3b_00aa_odBoxOk 2
      ⟨2331, 2347, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_50 :
    b3b_00aa_odBoxOk 2
      ⟨2347, 2363, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_51 :
    b3b_00aa_odBoxOk 2
      ⟨2363, 2379, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_52 :
    b3b_00aa_odBoxOk 2
      ⟨2379, 2395, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_53 :
    b3b_00aa_odBoxOk 2
      ⟨2395, 2411, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od2_g0_54 :
    b3b_00aa_odBoxOk 2
      ⟨2411, 2435, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def b3b_00aa_od2_g0_boxes : List OddFastBox :=
  [⟨1675, 1691, 512, 45, 12, 1, true⟩, ⟨1691, 1707, 512, 45, 12, 1, true⟩,
   ⟨1707, 1723, 512, 45, 13, 1, true⟩, ⟨1723, 1739, 512, 45, 14, 1, true⟩,
   ⟨1739, 1747, 512, 45, 13, 1, true⟩, ⟨1747, 1755, 512, 45, 13, 1, true⟩,
   ⟨1755, 1763, 512, 45, 13, 1, true⟩, ⟨1763, 1771, 512, 45, 14, 1, true⟩,
   ⟨1771, 1779, 512, 45, 14, 1, true⟩, ⟨1779, 1787, 512, 45, 14, 1, true⟩,
   ⟨1787, 1795, 512, 45, 13, 1, true⟩, ⟨1795, 1803, 512, 45, 15, 1, false⟩,
   ⟨1803, 1811, 512, 45, 14, 1, false⟩, ⟨1811, 1819, 512, 45, 13, 1, false⟩,
   ⟨1819, 1827, 512, 45, 13, 1, false⟩, ⟨1827, 1835, 512, 45, 13, 1, false⟩,
   ⟨1835, 1843, 512, 45, 12, 1, false⟩, ⟨1843, 1851, 512, 45, 12, 1, false⟩,
   ⟨1851, 1859, 512, 45, 12, 1, false⟩, ⟨1859, 1867, 512, 45, 12, 1, false⟩,
   ⟨1867, 1883, 512, 45, 13, 1, false⟩, ⟨1883, 1899, 512, 45, 13, 1, false⟩,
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
   ⟨2251, 2267, 512, 44, 11, 1, false⟩, ⟨2267, 2283, 512, 44, 11, 1, false⟩,
   ⟨2283, 2299, 512, 44, 11, 1, false⟩, ⟨2299, 2315, 512, 44, 11, 1, false⟩,
   ⟨2315, 2331, 512, 44, 11, 1, false⟩, ⟨2331, 2347, 512, 44, 11, 1, false⟩,
   ⟨2347, 2363, 512, 44, 11, 1, false⟩, ⟨2363, 2379, 512, 44, 11, 1, false⟩,
   ⟨2379, 2395, 512, 44, 10, 1, false⟩, ⟨2395, 2411, 512, 44, 10, 1, false⟩,
   ⟨2411, 2435, 512, 44, 11, 1, false⟩]
private theorem b3b_00aa_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_00aa_pPos b3b_00aa_pNeg b3b_00aa_pPosCol b3b_00aa_pNegCol
      5170 5184 12600 12615 10000 2 48 1 2435 512 1675 512 b3b_00aa_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od2_g0_54 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_00aa_od2_g0 :
    OnRect 5170 5184 12600 12615 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_00aa_alpha 48 1 2
        1675 512 2435 512) :=
  b3b_00aa_gOddSeg 2 1675 512 (by decide) 2435 512 (by decide)
    b3b_00aa_od2_g0_boxes rfl b3b_00aa_od2_g0_ok

private theorem b3b_00aa_od3_g0_0 :
    b3b_00aa_odBoxOk 3
      ⟨2151, 2167, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_1 :
    b3b_00aa_odBoxOk 3
      ⟨2167, 2183, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_2 :
    b3b_00aa_odBoxOk 3
      ⟨2183, 2199, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_3 :
    b3b_00aa_odBoxOk 3
      ⟨2199, 2215, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_4 :
    b3b_00aa_odBoxOk 3
      ⟨2215, 2231, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_5 :
    b3b_00aa_odBoxOk 3
      ⟨2231, 2247, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_6 :
    b3b_00aa_odBoxOk 3
      ⟨2247, 2263, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_7 :
    b3b_00aa_odBoxOk 3
      ⟨2263, 2279, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_8 :
    b3b_00aa_odBoxOk 3
      ⟨2279, 2295, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_9 :
    b3b_00aa_odBoxOk 3
      ⟨2295, 2303, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_10 :
    b3b_00aa_odBoxOk 3
      ⟨2303, 2311, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_11 :
    b3b_00aa_odBoxOk 3
      ⟨2311, 2319, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_12 :
    b3b_00aa_odBoxOk 3
      ⟨2319, 2327, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_13 :
    b3b_00aa_odBoxOk 3
      ⟨2327, 2335, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_14 :
    b3b_00aa_odBoxOk 3
      ⟨2335, 2343, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_15 :
    b3b_00aa_odBoxOk 3
      ⟨2343, 2351, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_16 :
    b3b_00aa_odBoxOk 3
      ⟨2351, 2359, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_17 :
    b3b_00aa_odBoxOk 3
      ⟨2359, 2367, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_18 :
    b3b_00aa_odBoxOk 3
      ⟨2367, 2375, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_19 :
    b3b_00aa_odBoxOk 3
      ⟨2375, 2383, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_20 :
    b3b_00aa_odBoxOk 3
      ⟨2383, 2391, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_21 :
    b3b_00aa_odBoxOk 3
      ⟨2391, 2399, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_22 :
    b3b_00aa_odBoxOk 3
      ⟨2399, 2407, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_23 :
    b3b_00aa_odBoxOk 3
      ⟨2407, 2415, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_24 :
    b3b_00aa_odBoxOk 3
      ⟨2415, 2423, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_25 :
    b3b_00aa_odBoxOk 3
      ⟨2423, 2431, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_26 :
    b3b_00aa_odBoxOk 3
      ⟨2431, 2439, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_27 :
    b3b_00aa_odBoxOk 3
      ⟨2439, 2447, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_28 :
    b3b_00aa_odBoxOk 3
      ⟨2447, 2455, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_29 :
    b3b_00aa_odBoxOk 3
      ⟨2455, 2463, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_30 :
    b3b_00aa_odBoxOk 3
      ⟨2463, 2471, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_31 :
    b3b_00aa_odBoxOk 3
      ⟨2471, 2487, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_32 :
    b3b_00aa_odBoxOk 3
      ⟨2487, 2503, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_33 :
    b3b_00aa_odBoxOk 3
      ⟨2503, 2519, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_34 :
    b3b_00aa_odBoxOk 3
      ⟨2519, 2535, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_35 :
    b3b_00aa_odBoxOk 3
      ⟨2535, 2551, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_36 :
    b3b_00aa_odBoxOk 3
      ⟨2551, 2567, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_37 :
    b3b_00aa_odBoxOk 3
      ⟨2567, 2583, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_38 :
    b3b_00aa_odBoxOk 3
      ⟨2583, 2599, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_39 :
    b3b_00aa_odBoxOk 3
      ⟨2599, 2615, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_40 :
    b3b_00aa_odBoxOk 3
      ⟨2615, 2631, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_41 :
    b3b_00aa_odBoxOk 3
      ⟨2631, 2647, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_42 :
    b3b_00aa_odBoxOk 3
      ⟨2647, 2663, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_43 :
    b3b_00aa_odBoxOk 3
      ⟨2663, 2679, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_g0_44 :
    b3b_00aa_odBoxOk 3
      ⟨2679, 2695, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def b3b_00aa_od3_g0_boxes : List OddFastBox :=
  [⟨2151, 2167, 512, 44, 12, 1, true⟩, ⟨2167, 2183, 512, 44, 12, 1, true⟩,
   ⟨2183, 2199, 512, 44, 12, 1, true⟩, ⟨2199, 2215, 512, 44, 12, 1, true⟩,
   ⟨2215, 2231, 512, 44, 12, 1, true⟩, ⟨2231, 2247, 512, 44, 12, 1, true⟩,
   ⟨2247, 2263, 512, 44, 13, 1, true⟩, ⟨2263, 2279, 512, 44, 14, 1, true⟩,
   ⟨2279, 2295, 512, 44, 14, 1, true⟩, ⟨2295, 2303, 512, 44, 12, 1, true⟩,
   ⟨2303, 2311, 512, 44, 12, 1, true⟩, ⟨2311, 2319, 512, 44, 13, 1, false⟩,
   ⟨2319, 2327, 512, 44, 14, 1, false⟩, ⟨2327, 2335, 512, 44, 14, 1, false⟩,
   ⟨2335, 2343, 512, 44, 14, 1, false⟩, ⟨2343, 2351, 512, 44, 14, 1, false⟩,
   ⟨2351, 2359, 512, 44, 14, 1, false⟩, ⟨2359, 2367, 512, 44, 14, 1, false⟩,
   ⟨2367, 2375, 512, 44, 14, 1, false⟩, ⟨2375, 2383, 512, 44, 14, 1, false⟩,
   ⟨2383, 2391, 512, 44, 13, 1, false⟩, ⟨2391, 2399, 512, 44, 13, 1, false⟩,
   ⟨2399, 2407, 512, 44, 13, 1, false⟩, ⟨2407, 2415, 512, 44, 13, 1, false⟩,
   ⟨2415, 2423, 512, 44, 12, 1, false⟩, ⟨2423, 2431, 512, 44, 12, 1, false⟩,
   ⟨2431, 2439, 512, 44, 12, 1, false⟩, ⟨2439, 2447, 512, 44, 12, 1, false⟩,
   ⟨2447, 2455, 512, 44, 12, 1, false⟩, ⟨2455, 2463, 512, 44, 12, 1, false⟩,
   ⟨2463, 2471, 512, 44, 12, 1, false⟩, ⟨2471, 2487, 512, 44, 14, 1, false⟩,
   ⟨2487, 2503, 512, 44, 13, 1, false⟩, ⟨2503, 2519, 512, 44, 12, 1, false⟩,
   ⟨2519, 2535, 512, 44, 12, 1, false⟩, ⟨2535, 2551, 512, 44, 12, 1, false⟩,
   ⟨2551, 2567, 512, 44, 12, 1, false⟩, ⟨2567, 2583, 512, 43, 11, 1, false⟩,
   ⟨2583, 2599, 512, 43, 11, 1, false⟩, ⟨2599, 2615, 512, 43, 11, 1, false⟩,
   ⟨2615, 2631, 512, 43, 11, 1, false⟩, ⟨2631, 2647, 512, 43, 11, 1, false⟩,
   ⟨2647, 2663, 512, 43, 11, 1, false⟩, ⟨2663, 2679, 512, 43, 10, 1, false⟩,
   ⟨2679, 2695, 512, 43, 10, 1, false⟩]
private theorem b3b_00aa_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_00aa_pPos b3b_00aa_pNeg b3b_00aa_pPosCol b3b_00aa_pNegCol
      5170 5184 12600 12615 10000 3 48 1 2695 512 2151 512 b3b_00aa_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od3_g0_44 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_00aa_od3_g0 :
    OnRect 5170 5184 12600 12615 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_00aa_alpha 48 1 3
        2151 512 2695 512) :=
  b3b_00aa_gOddSeg 3 2151 512 (by decide) 2695 512 (by decide)
    b3b_00aa_od3_g0_boxes rfl b3b_00aa_od3_g0_ok

private theorem b3b_00aa_od5_g0_0 :
    b3b_00aa_odBoxOk 5
      ⟨6523, 6541, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_g0_1 :
    b3b_00aa_odBoxOk 5
      ⟨6541, 6559, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_g0_2 :
    b3b_00aa_odBoxOk 5
      ⟨6559, 6577, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_g0_3 :
    b3b_00aa_odBoxOk 5
      ⟨6577, 6595, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_g0_4 :
    b3b_00aa_odBoxOk 5
      ⟨6595, 6613, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_g0_5 :
    b3b_00aa_odBoxOk 5
      ⟨6613, 6631, 1024, 42, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_g0_6 :
    b3b_00aa_odBoxOk 5
      ⟨6631, 6640, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_g0_7 :
    b3b_00aa_odBoxOk 5
      ⟨6640, 6649, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_g0_8 :
    b3b_00aa_odBoxOk 5
      ⟨6649, 6658, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_g0_9 :
    b3b_00aa_odBoxOk 5
      ⟨6658, 6667, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_g0_10 :
    b3b_00aa_odBoxOk 5
      ⟨6667, 6676, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_g0_11 :
    b3b_00aa_odBoxOk 5
      ⟨6676, 6685, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_g0_12 :
    b3b_00aa_odBoxOk 5
      ⟨6685, 6703, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_g0_13 :
    b3b_00aa_odBoxOk 5
      ⟨6703, 6721, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_g0_14 :
    b3b_00aa_odBoxOk 5
      ⟨6721, 6739, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_g0_15 :
    b3b_00aa_odBoxOk 5
      ⟨6739, 6757, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_g0_16 :
    b3b_00aa_odBoxOk 5
      ⟨6757, 6775, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_g0_17 :
    b3b_00aa_odBoxOk 5
      ⟨6775, 6793, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_g0_18 :
    b3b_00aa_odBoxOk 5
      ⟨6793, 6811, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def b3b_00aa_od5_g0_boxes : List OddFastBox :=
  [⟨6523, 6541, 1024, 42, 11, 1, true⟩, ⟨6541, 6559, 1024, 42, 11, 1, true⟩,
   ⟨6559, 6577, 1024, 42, 12, 1, true⟩, ⟨6577, 6595, 1024, 42, 12, 1, true⟩,
   ⟨6595, 6613, 1024, 42, 14, 1, true⟩, ⟨6613, 6631, 1024, 42, 16, 4, true⟩,
   ⟨6631, 6640, 1024, 42, 13, 1, true⟩, ⟨6640, 6649, 1024, 42, 13, 1, true⟩,
   ⟨6649, 6658, 1024, 42, 13, 1, true⟩, ⟨6658, 6667, 1024, 42, 13, 1, false⟩,
   ⟨6667, 6676, 1024, 42, 12, 1, false⟩, ⟨6676, 6685, 1024, 42, 12, 1, false⟩,
   ⟨6685, 6703, 1024, 42, 14, 1, false⟩, ⟨6703, 6721, 1024, 42, 12, 1, false⟩,
   ⟨6721, 6739, 1024, 42, 12, 1, false⟩, ⟨6739, 6757, 1024, 42, 11, 1, false⟩,
   ⟨6757, 6775, 1024, 42, 11, 1, false⟩, ⟨6775, 6793, 1024, 42, 11, 1, false⟩,
   ⟨6793, 6811, 1024, 42, 10, 1, false⟩]
private theorem b3b_00aa_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_00aa_pPos b3b_00aa_pNeg b3b_00aa_pPosCol b3b_00aa_pNegCol
      5170 5184 12600 12615 10000 5 48 1 6811 1024 6523 1024 b3b_00aa_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_00aa_od5_g0_18 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_00aa_od5_g0 :
    OnRect 5170 5184 12600 12615 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_00aa_alpha 48 1 5
        6523 1024 6811 1024) :=
  b3b_00aa_gOddSeg 5 6523 1024 (by decide) 6811 1024 (by decide)
    b3b_00aa_od5_g0_boxes rfl b3b_00aa_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
