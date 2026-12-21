/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A07bbbaCore

/-!
# Tile-level gap boxes for `b6r3a_07bbba` (windows the parent `pcp010` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r3a_07bbba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r3a_07bbba_m11 b6r3a_07bbba_m12 b6r3a_07bbba_m22
      b6r3a_07bbba_m11Col b6r3a_07bbba_m12Col b6r3a_07bbba_m22Col
      b6r3a_07bbba_hsI b6r3a_07bbba_hσI b6r3a_07bbba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 82818 82825 223820 223840 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r3a_07bbba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r3a_07bbba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r3a_07bbba_m11 b6r3a_07bbba_m12 b6r3a_07bbba_m22
    b6r3a_07bbba_m11Col b6r3a_07bbba_m12Col b6r3a_07bbba_m22Col
    (by decide) (by decide) (by decide) b6r3a_07bbba_mat_ok
    b6r3a_07bbba_m11Col_ok b6r3a_07bbba_m12Col_ok b6r3a_07bbba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r3a_07bbba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r3a_07bbba_pPos b6r3a_07bbba_pNeg
      b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 82818 82825 223820 223840 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_07bbba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r3a_07bbba_δ0I.Mem s35_scale
      (((223820 + 223840 - (82818 + 82825) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r3a_07bbba_hδI.Mem s35_scale
      (((223840 - 223820 + (82825 - 82818) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r3a_07bbba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r3a_07bbba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r3a_07bbba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r3a_07bbba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r3a_07bbba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r3a_07bbba_psi_ok
    b6r3a_07bbba_pPosCol_ok b6r3a_07bbba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r3a_07bbba_ev4_g0_0 :
    b6r3a_07bbba_evBoxOk 4
      ⟨2560, 2561, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_ev4_g0_1 :
    b6r3a_07bbba_evBoxOk 4
      ⟨2561, 2562, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_ev4_g0_2 :
    b6r3a_07bbba_evBoxOk 4
      ⟨1281, 1282, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_ev4_g0_3 :
    b6r3a_07bbba_evBoxOk 4
      ⟨1282, 1283, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_ev4_g0_4 :
    b6r3a_07bbba_evBoxOk 4
      ⟨1283, 1284, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private def b6r3a_07bbba_ev4_g0_boxes : List EvenFastBox :=
  [⟨2560, 2561, 512, 26, 7, 1⟩, ⟨2561, 2562, 512, 26, 7, 1⟩, ⟨1281, 1282, 256, 26, 8, 1⟩,
   ⟨1282, 1283, 256, 26, 8, 1⟩, ⟨1283, 1284, 256, 26, 8, 1⟩]
private theorem b6r3a_07bbba_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_m11 b6r3a_07bbba_m12 b6r3a_07bbba_m22
      b6r3a_07bbba_m11Col b6r3a_07bbba_m12Col b6r3a_07bbba_m22Col
      b6r3a_07bbba_hsI b6r3a_07bbba_hσI b6r3a_07bbba_heI
      4 48 1 1284 256 2560 512 b6r3a_07bbba_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r3a_07bbba_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r3a_07bbba_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r3a_07bbba_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r3a_07bbba_ev4_g0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r3a_07bbba_ev4_g0_4 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r3a_07bbba_ev4_g0 :
    OnRect 82818 82825 223820 223840 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r3a_07bbba_alpha 48 1 4
        2560 512 1284 256) :=
  b6r3a_07bbba_gEvenSeg 4 2560 512 (by decide) 1284 256 (by decide)
    b6r3a_07bbba_ev4_g0_boxes rfl b6r3a_07bbba_ev4_g0_ok

private theorem b6r3a_07bbba_od0_g0_0 :
    b6r3a_07bbba_odBoxOk 0
      ⟨1615, 1617, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od0_g0_1 :
    b6r3a_07bbba_odBoxOk 0
      ⟨1617, 1619, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r3a_07bbba_od0_g0_boxes : List OddFastBox :=
  [⟨1615, 1617, 256, 42, 14, 1, false⟩, ⟨1617, 1619, 256, 42, 14, 1, false⟩]
private theorem b6r3a_07bbba_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 0 48 1 1619 256 1615 256 b6r3a_07bbba_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r3a_07bbba_od0_g0 :
    OnRect 82818 82825 223820 223840 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_07bbba_alpha 48 1 0
        1615 256 1619 256) :=
  b6r3a_07bbba_gOddSeg 0 1615 256 (by decide) 1619 256 (by decide)
    b6r3a_07bbba_od0_g0_boxes rfl b6r3a_07bbba_od0_g0_ok

private theorem b6r3a_07bbba_od2_g0_0 :
    b6r3a_07bbba_odBoxOk 2
      ⟨2093, 2098, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g0_1 :
    b6r3a_07bbba_odBoxOk 2
      ⟨2098, 2103, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g0_2 :
    b6r3a_07bbba_odBoxOk 2
      ⟨2103, 2108, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g0_3 :
    b6r3a_07bbba_odBoxOk 2
      ⟨2108, 2113, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g0_4 :
    b6r3a_07bbba_odBoxOk 2
      ⟨2113, 2118, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g0_5 :
    b6r3a_07bbba_odBoxOk 2
      ⟨2118, 2123, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g0_6 :
    b6r3a_07bbba_odBoxOk 2
      ⟨2123, 2128, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g0_7 :
    b6r3a_07bbba_odBoxOk 2
      ⟨2128, 2133, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r3a_07bbba_od2_g0_boxes : List OddFastBox :=
  [⟨2093, 2098, 512, 44, 15, 1, false⟩, ⟨2098, 2103, 512, 44, 15, 1, false⟩,
   ⟨2103, 2108, 512, 44, 15, 1, false⟩, ⟨2108, 2113, 512, 44, 15, 1, false⟩,
   ⟨2113, 2118, 512, 44, 15, 1, false⟩, ⟨2118, 2123, 512, 44, 15, 1, false⟩,
   ⟨2123, 2128, 512, 44, 15, 1, false⟩, ⟨2128, 2133, 512, 44, 15, 1, false⟩]
private theorem b6r3a_07bbba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 2 48 1 2133 512 2093 512 b6r3a_07bbba_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6r3a_07bbba_od2_g0 :
    OnRect 82818 82825 223820 223840 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_07bbba_alpha 48 1 2
        2093 512 2133 512) :=
  b6r3a_07bbba_gOddSeg 2 2093 512 (by decide) 2133 512 (by decide)
    b6r3a_07bbba_od2_g0_boxes rfl b6r3a_07bbba_od2_g0_ok

private theorem b6r3a_07bbba_od2_g1_0 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11632, 11647, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_1 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11647, 11662, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_2 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11662, 11677, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_3 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11677, 11692, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_4 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11692, 11707, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_5 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11707, 11722, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_6 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11722, 11737, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_7 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11737, 11752, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_8 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11752, 11767, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_9 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11767, 11782, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_10 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11782, 11797, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_11 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11797, 11812, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_12 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11812, 11827, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_13 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11827, 11842, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_14 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11842, 11857, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_15 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11857, 11872, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_16 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11872, 11887, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_17 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11887, 11902, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_18 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11902, 11917, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_19 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11917, 11932, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_20 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11932, 11947, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_21 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11947, 11962, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_22 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11962, 11977, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_23 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11977, 11992, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_24 :
    b6r3a_07bbba_odBoxOk 2
      ⟨11992, 12007, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_25 :
    b6r3a_07bbba_odBoxOk 2
      ⟨12007, 12022, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_26 :
    b6r3a_07bbba_odBoxOk 2
      ⟨12022, 12037, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_27 :
    b6r3a_07bbba_odBoxOk 2
      ⟨12037, 12052, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_28 :
    b6r3a_07bbba_odBoxOk 2
      ⟨12052, 12067, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_29 :
    b6r3a_07bbba_odBoxOk 2
      ⟨12067, 12082, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_30 :
    b6r3a_07bbba_odBoxOk 2
      ⟨12082, 12097, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od2_g1_31 :
    b6r3a_07bbba_odBoxOk 2
      ⟨12097, 12112, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r3a_07bbba_od2_g1_boxes : List OddFastBox :=
  [⟨11632, 11647, 2048, 49, 14, 1, false⟩, ⟨11647, 11662, 2048, 49, 15, 1, false⟩,
   ⟨11662, 11677, 2048, 49, 15, 1, false⟩, ⟨11677, 11692, 2048, 49, 15, 1, false⟩,
   ⟨11692, 11707, 2048, 49, 15, 1, false⟩, ⟨11707, 11722, 2048, 49, 15, 1, false⟩,
   ⟨11722, 11737, 2048, 49, 15, 1, false⟩, ⟨11737, 11752, 2048, 49, 15, 1, false⟩,
   ⟨11752, 11767, 2048, 49, 15, 1, false⟩, ⟨11767, 11782, 2048, 49, 15, 1, false⟩,
   ⟨11782, 11797, 2048, 49, 15, 1, false⟩, ⟨11797, 11812, 2048, 49, 15, 1, false⟩,
   ⟨11812, 11827, 2048, 49, 15, 1, false⟩, ⟨11827, 11842, 2048, 49, 16, 1, false⟩,
   ⟨11842, 11857, 2048, 49, 16, 1, false⟩, ⟨11857, 11872, 2048, 49, 16, 1, false⟩,
   ⟨11872, 11887, 2048, 49, 16, 1, false⟩, ⟨11887, 11902, 2048, 49, 16, 1, false⟩,
   ⟨11902, 11917, 2048, 49, 16, 1, false⟩, ⟨11917, 11932, 2048, 49, 16, 1, false⟩,
   ⟨11932, 11947, 2048, 49, 16, 1, false⟩, ⟨11947, 11962, 2048, 49, 16, 1, false⟩,
   ⟨11962, 11977, 2048, 49, 16, 1, false⟩, ⟨11977, 11992, 2048, 49, 16, 1, false⟩,
   ⟨11992, 12007, 2048, 49, 15, 1, false⟩, ⟨12007, 12022, 2048, 49, 15, 1, false⟩,
   ⟨12022, 12037, 2048, 49, 15, 1, false⟩, ⟨12037, 12052, 2048, 49, 15, 1, false⟩,
   ⟨12052, 12067, 2048, 49, 15, 1, false⟩, ⟨12067, 12082, 2048, 49, 15, 1, false⟩,
   ⟨12082, 12097, 2048, 49, 15, 1, false⟩, ⟨12097, 12112, 2048, 49, 15, 1, false⟩]
private theorem b6r3a_07bbba_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 2 48 1 12112 2048 11632 2048 b6r3a_07bbba_od2_g1_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od2_g1_31 <|
  checkOddSegFast_nil (by decide)

private theorem b6r3a_07bbba_od2_g1 :
    OnRect 82818 82825 223820 223840 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_07bbba_alpha 48 1 2
        11632 2048 12112 2048) :=
  b6r3a_07bbba_gOddSeg 2 11632 2048 (by decide) 12112 2048 (by decide)
    b6r3a_07bbba_od2_g1_boxes rfl b6r3a_07bbba_od2_g1_ok

private theorem b6r3a_07bbba_od3_g0_0 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4719, 4724, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_g0_1 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4724, 4729, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_g0_2 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4729, 4734, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_g0_3 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4734, 4739, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_g0_4 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4739, 4744, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_g0_5 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4744, 4749, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_g0_6 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4749, 4754, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_g0_7 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4754, 4759, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_g0_8 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4759, 4764, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_g0_9 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4764, 4769, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_g0_10 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4769, 4774, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_g0_11 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4774, 4779, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_g0_12 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4779, 4784, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_g0_13 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4784, 4789, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_g0_14 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4789, 4794, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_g0_15 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4794, 4799, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r3a_07bbba_od3_g0_boxes : List OddFastBox :=
  [⟨4719, 4724, 1024, 50, 15, 1, false⟩, ⟨4724, 4729, 1024, 50, 16, 1, false⟩,
   ⟨4729, 4734, 1024, 50, 16, 1, false⟩, ⟨4734, 4739, 1024, 50, 16, 1, false⟩,
   ⟨4739, 4744, 1024, 50, 16, 1, false⟩, ⟨4744, 4749, 1024, 50, 17, 1, false⟩,
   ⟨4749, 4754, 1024, 50, 17, 1, false⟩, ⟨4754, 4759, 1024, 50, 17, 1, false⟩,
   ⟨4759, 4764, 1024, 50, 17, 1, false⟩, ⟨4764, 4769, 1024, 50, 17, 1, false⟩,
   ⟨4769, 4774, 1024, 50, 16, 1, false⟩, ⟨4774, 4779, 1024, 50, 16, 1, false⟩,
   ⟨4779, 4784, 1024, 50, 16, 1, false⟩, ⟨4784, 4789, 1024, 50, 16, 1, false⟩,
   ⟨4789, 4794, 1024, 50, 15, 1, false⟩, ⟨4794, 4799, 1024, 50, 15, 1, false⟩]
private theorem b6r3a_07bbba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 3 48 1 4799 1024 4719 1024 b6r3a_07bbba_od3_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od3_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6r3a_07bbba_od3_g0 :
    OnRect 82818 82825 223820 223840 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_07bbba_alpha 48 1 3
        4719 1024 4799 1024) :=
  b6r3a_07bbba_gOddSeg 3 4719 1024 (by decide) 4799 1024 (by decide)
    b6r3a_07bbba_od3_g0_boxes rfl b6r3a_07bbba_od3_g0_ok

private theorem b6r3a_07bbba_od4_g0_0 :
    b6r3a_07bbba_odBoxOk 4
      ⟨1565, 1566, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od4_g0_1 :
    b6r3a_07bbba_odBoxOk 4
      ⟨1566, 1567, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od4_g0_2 :
    b6r3a_07bbba_odBoxOk 4
      ⟨1567, 1568, 256, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od4_g0_3 :
    b6r3a_07bbba_odBoxOk 4
      ⟨1568, 1569, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od4_g0_4 :
    b6r3a_07bbba_odBoxOk 4
      ⟨1569, 1570, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od4_g0_5 :
    b6r3a_07bbba_odBoxOk 4
      ⟨1570, 1571, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od4_g0_6 :
    b6r3a_07bbba_odBoxOk 4
      ⟨1571, 1573, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r3a_07bbba_od4_g0_boxes : List OddFastBox :=
  [⟨1565, 1566, 256, 48, 15, 1, false⟩, ⟨1566, 1567, 256, 48, 16, 1, false⟩,
   ⟨1567, 1568, 256, 48, 17, 1, false⟩, ⟨1568, 1569, 256, 48, 16, 1, false⟩,
   ⟨1569, 1570, 256, 48, 15, 1, false⟩, ⟨1570, 1571, 256, 48, 15, 1, false⟩,
   ⟨1571, 1573, 256, 42, 15, 1, false⟩]
private theorem b6r3a_07bbba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 4 48 1 1573 256 1565 256 b6r3a_07bbba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od4_g0_6 <|
  checkOddSegFast_nil (by decide)

private theorem b6r3a_07bbba_od4_g0 :
    OnRect 82818 82825 223820 223840 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_07bbba_alpha 48 1 4
        1565 256 1573 256) :=
  b6r3a_07bbba_gOddSeg 4 1565 256 (by decide) 1573 256 (by decide)
    b6r3a_07bbba_od4_g0_boxes rfl b6r3a_07bbba_od4_g0_ok

private theorem b6r3a_07bbba_od6_g0_0 :
    b6r3a_07bbba_odBoxOk 6
      ⟨8135, 8139, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od6_g0_1 :
    b6r3a_07bbba_odBoxOk 6
      ⟨8139, 8143, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od6_g0_2 :
    b6r3a_07bbba_odBoxOk 6
      ⟨8143, 8147, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od6_g0_3 :
    b6r3a_07bbba_odBoxOk 6
      ⟨8147, 8151, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r3a_07bbba_od6_g0_boxes : List OddFastBox :=
  [⟨8135, 8139, 1024, 47, 14, 1, false⟩, ⟨8139, 8143, 1024, 47, 15, 1, false⟩,
   ⟨8143, 8147, 1024, 47, 14, 1, false⟩, ⟨8147, 8151, 1024, 47, 14, 1, false⟩]
private theorem b6r3a_07bbba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 6 48 1 8151 1024 8135 1024 b6r3a_07bbba_od6_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbba_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r3a_07bbba_od6_g0 :
    OnRect 82818 82825 223820 223840 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_07bbba_alpha 48 1 6
        8135 1024 8151 1024) :=
  b6r3a_07bbba_gOddSeg 6 8135 1024 (by decide) 8151 1024 (by decide)
    b6r3a_07bbba_od6_g0_boxes rfl b6r3a_07bbba_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
