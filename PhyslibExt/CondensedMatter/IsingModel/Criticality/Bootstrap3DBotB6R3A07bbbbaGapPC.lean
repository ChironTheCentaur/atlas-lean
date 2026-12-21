/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A07bbbbaCore

/-!
# Tile-level gap boxes for `b6r3a_07bbbba` (windows the parent `pcp010` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r3a_07bbbba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r3a_07bbbba_m11 b6r3a_07bbbba_m12
        b6r3a_07bbbba_m22
      b6r3a_07bbbba_m11Col b6r3a_07bbbba_m12Col b6r3a_07bbbba_m22Col
      b6r3a_07bbbba_hsI b6r3a_07bbbba_hσI b6r3a_07bbbba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 82825 82832 223820 223830 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r3a_07bbbba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r3a_07bbbba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r3a_07bbbba_m11 b6r3a_07bbbba_m12 b6r3a_07bbbba_m22
    b6r3a_07bbbba_m11Col b6r3a_07bbbba_m12Col b6r3a_07bbbba_m22Col
    (by decide) (by decide) (by decide) b6r3a_07bbbba_mat_ok
    b6r3a_07bbbba_m11Col_ok b6r3a_07bbbba_m12Col_ok b6r3a_07bbbba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r3a_07bbbba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg
      b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 82825 82832 223820 223830 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_07bbbba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r3a_07bbbba_δ0I.Mem s35_scale
      (((223820 + 223830 - (82825 + 82832) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r3a_07bbbba_hδI.Mem s35_scale
      (((223830 - 223820 + (82832 - 82825) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r3a_07bbbba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r3a_07bbbba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r3a_07bbbba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r3a_07bbbba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide)
      b6r3a_07bbbba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r3a_07bbbba_psi_ok
    b6r3a_07bbbba_pPosCol_ok b6r3a_07bbbba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r3a_07bbbba_ev4_g0_0 :
    b6r3a_07bbbba_evBoxOk 4
      ⟨2560, 2561, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_ev4_g0_1 :
    b6r3a_07bbbba_evBoxOk 4
      ⟨2561, 2563, 512, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_ev4_g0_2 :
    b6r3a_07bbbba_evBoxOk 4
      ⟨2563, 2565, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_ev4_g0_3 :
    b6r3a_07bbbba_evBoxOk 4
      ⟨5130, 5133, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_ev4_g0_4 :
    b6r3a_07bbbba_evBoxOk 4
      ⟨5133, 5136, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private def b6r3a_07bbbba_ev4_g0_boxes : List EvenFastBox :=
  [⟨2560, 2561, 512, 26, 7, 1⟩, ⟨2561, 2563, 512, 26, 9, 1⟩, ⟨2563, 2565, 512, 26, 8, 1⟩,
   ⟨5130, 5133, 1024, 26, 7, 1⟩, ⟨5133, 5136, 1024, 26, 8, 1⟩]
private theorem b6r3a_07bbbba_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_m11 b6r3a_07bbbba_m12 b6r3a_07bbbba_m22
      b6r3a_07bbbba_m11Col b6r3a_07bbbba_m12Col b6r3a_07bbbba_m22Col
      b6r3a_07bbbba_hsI b6r3a_07bbbba_hσI b6r3a_07bbbba_heI
      4 48 1 5136 1024 2560 512 b6r3a_07bbbba_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r3a_07bbbba_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r3a_07bbbba_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r3a_07bbbba_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r3a_07bbbba_ev4_g0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r3a_07bbbba_ev4_g0_4 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r3a_07bbbba_ev4_g0 :
    OnRect 82825 82832 223820 223830 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r3a_07bbbba_alpha 48 1 4
        2560 512 5136 1024) :=
  b6r3a_07bbbba_gEvenSeg 4 2560 512 (by decide) 5136 1024 (by decide)
    b6r3a_07bbbba_ev4_g0_boxes rfl b6r3a_07bbbba_ev4_g0_ok

private theorem b6r3a_07bbbba_od0_g0_0 :
    b6r3a_07bbbba_odBoxOk 0
      ⟨1615, 1617, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od0_g0_1 :
    b6r3a_07bbbba_odBoxOk 0
      ⟨1617, 1619, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r3a_07bbbba_od0_g0_boxes : List OddFastBox :=
  [⟨1615, 1617, 256, 42, 14, 1, false⟩, ⟨1617, 1619, 256, 42, 14, 1, false⟩]
private theorem b6r3a_07bbbba_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 0 48 1 1619 256 1615 256 b6r3a_07bbbba_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r3a_07bbbba_od0_g0 :
    OnRect 82825 82832 223820 223830 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_07bbbba_alpha 48 1 0
        1615 256 1619 256) :=
  b6r3a_07bbbba_gOddSeg 0 1615 256 (by decide) 1619 256 (by decide)
    b6r3a_07bbbba_od0_g0_boxes rfl b6r3a_07bbbba_od0_g0_ok

private theorem b6r3a_07bbbba_od2_g0_0 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2093, 2098, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g0_1 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2098, 2103, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g0_2 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2103, 2108, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g0_3 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2108, 2113, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g0_4 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2113, 2118, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g0_5 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2118, 2123, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g0_6 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2123, 2128, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g0_7 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2128, 2133, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r3a_07bbbba_od2_g0_boxes : List OddFastBox :=
  [⟨2093, 2098, 512, 44, 15, 1, false⟩, ⟨2098, 2103, 512, 44, 15, 1, false⟩,
   ⟨2103, 2108, 512, 44, 15, 1, false⟩, ⟨2108, 2113, 512, 44, 15, 1, false⟩,
   ⟨2113, 2118, 512, 44, 15, 1, false⟩, ⟨2118, 2123, 512, 44, 15, 1, false⟩,
   ⟨2123, 2128, 512, 44, 15, 1, false⟩, ⟨2128, 2133, 512, 44, 15, 1, false⟩]
private theorem b6r3a_07bbbba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 2 48 1 2133 512 2093 512 b6r3a_07bbbba_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6r3a_07bbbba_od2_g0 :
    OnRect 82825 82832 223820 223830 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_07bbbba_alpha 48 1 2
        2093 512 2133 512) :=
  b6r3a_07bbbba_gOddSeg 2 2093 512 (by decide) 2133 512 (by decide)
    b6r3a_07bbbba_od2_g0_boxes rfl b6r3a_07bbbba_od2_g0_ok

private theorem b6r3a_07bbbba_od2_g1_0 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨11632, 11647, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_1 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨11647, 11662, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_2 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨11662, 11677, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_3 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨11677, 11692, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_4 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨11692, 11707, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_5 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨11707, 11722, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_6 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨11722, 11737, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_7 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨11737, 11752, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_8 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23504, 23519, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_9 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23519, 23534, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_10 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23534, 23549, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_11 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23549, 23564, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_12 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23564, 23579, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_13 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23579, 23594, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_14 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23594, 23609, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_15 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23609, 23624, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_16 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23624, 23639, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_17 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23639, 23654, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_18 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23654, 23669, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_19 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23669, 23684, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_20 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23684, 23699, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_21 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23699, 23714, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_22 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23714, 23729, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_23 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23729, 23744, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_24 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23744, 23759, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_25 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23759, 23774, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_26 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23774, 23789, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_27 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23789, 23804, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_28 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23804, 23819, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_29 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23819, 23834, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_30 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23834, 23849, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_31 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23849, 23864, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_32 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23864, 23879, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_33 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23879, 23894, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_34 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23894, 23909, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_35 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23909, 23924, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_36 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23924, 23939, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_37 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23939, 23954, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_38 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23954, 23969, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_39 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23969, 23984, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_40 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23984, 23999, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_41 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨23999, 24014, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_42 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨24014, 24029, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_43 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨24029, 24044, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_44 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨24044, 24059, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_45 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨24059, 24074, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_46 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨24074, 24089, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_47 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨24089, 24104, 4096, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_48 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨12052, 12067, 2048, 49, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_49 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨12067, 12082, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_50 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨12082, 12097, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_g1_51 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨12097, 12112, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r3a_07bbbba_od2_g1_boxes : List OddFastBox :=
  [⟨11632, 11647, 2048, 49, 15, 1, false⟩, ⟨11647, 11662, 2048, 49, 15, 1, false⟩,
   ⟨11662, 11677, 2048, 49, 15, 1, false⟩, ⟨11677, 11692, 2048, 49, 15, 1, false⟩,
   ⟨11692, 11707, 2048, 49, 15, 1, false⟩, ⟨11707, 11722, 2048, 49, 15, 1, false⟩,
   ⟨11722, 11737, 2048, 49, 16, 1, false⟩, ⟨11737, 11752, 2048, 49, 16, 1, false⟩,
   ⟨23504, 23519, 4096, 49, 15, 1, false⟩, ⟨23519, 23534, 4096, 49, 15, 1, false⟩,
   ⟨23534, 23549, 4096, 49, 15, 1, false⟩, ⟨23549, 23564, 4096, 49, 15, 1, false⟩,
   ⟨23564, 23579, 4096, 49, 15, 1, false⟩, ⟨23579, 23594, 4096, 49, 15, 1, false⟩,
   ⟨23594, 23609, 4096, 49, 15, 1, false⟩, ⟨23609, 23624, 4096, 49, 15, 1, false⟩,
   ⟨23624, 23639, 4096, 49, 15, 1, false⟩, ⟨23639, 23654, 4096, 49, 15, 1, false⟩,
   ⟨23654, 23669, 4096, 49, 15, 1, false⟩, ⟨23669, 23684, 4096, 49, 15, 1, false⟩,
   ⟨23684, 23699, 4096, 49, 15, 1, false⟩, ⟨23699, 23714, 4096, 49, 15, 1, false⟩,
   ⟨23714, 23729, 4096, 49, 15, 1, false⟩, ⟨23729, 23744, 4096, 49, 15, 1, false⟩,
   ⟨23744, 23759, 4096, 49, 15, 1, false⟩, ⟨23759, 23774, 4096, 49, 15, 1, false⟩,
   ⟨23774, 23789, 4096, 49, 15, 1, false⟩, ⟨23789, 23804, 4096, 49, 15, 1, false⟩,
   ⟨23804, 23819, 4096, 49, 15, 1, false⟩, ⟨23819, 23834, 4096, 49, 15, 1, false⟩,
   ⟨23834, 23849, 4096, 49, 15, 1, false⟩, ⟨23849, 23864, 4096, 49, 15, 1, false⟩,
   ⟨23864, 23879, 4096, 49, 15, 1, false⟩, ⟨23879, 23894, 4096, 49, 15, 1, false⟩,
   ⟨23894, 23909, 4096, 49, 15, 1, false⟩, ⟨23909, 23924, 4096, 49, 15, 1, false⟩,
   ⟨23924, 23939, 4096, 49, 15, 1, false⟩, ⟨23939, 23954, 4096, 49, 15, 1, false⟩,
   ⟨23954, 23969, 4096, 49, 15, 1, false⟩, ⟨23969, 23984, 4096, 49, 15, 1, false⟩,
   ⟨23984, 23999, 4096, 49, 15, 1, false⟩, ⟨23999, 24014, 4096, 49, 15, 1, false⟩,
   ⟨24014, 24029, 4096, 49, 15, 1, false⟩, ⟨24029, 24044, 4096, 49, 15, 1, false⟩,
   ⟨24044, 24059, 4096, 49, 15, 1, false⟩, ⟨24059, 24074, 4096, 49, 15, 1, false⟩,
   ⟨24074, 24089, 4096, 49, 15, 1, false⟩, ⟨24089, 24104, 4096, 49, 14, 1, false⟩,
   ⟨12052, 12067, 2048, 49, 17, 1, false⟩, ⟨12067, 12082, 2048, 49, 16, 1, false⟩,
   ⟨12082, 12097, 2048, 49, 15, 1, false⟩, ⟨12097, 12112, 2048, 49, 15, 1, false⟩]
private theorem b6r3a_07bbbba_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 2 48 1 12112 2048 11632 2048 b6r3a_07bbbba_od2_g1_boxes =
          true :=
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_38 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_39 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_40 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_41 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_42 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_43 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_44 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_45 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_46 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_47 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_48 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_49 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_50 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_g1_51 <|
  checkOddSegFast_nil (by decide)

private theorem b6r3a_07bbbba_od2_g1 :
    OnRect 82825 82832 223820 223830 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_07bbbba_alpha 48 1 2
        11632 2048 12112 2048) :=
  b6r3a_07bbbba_gOddSeg 2 11632 2048 (by decide) 12112 2048 (by decide)
    b6r3a_07bbbba_od2_g1_boxes rfl b6r3a_07bbbba_od2_g1_ok

private theorem b6r3a_07bbbba_od3_g0_0 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨4719, 4724, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_1 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨4724, 4729, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_2 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨4729, 4734, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_3 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨4734, 4739, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_4 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨4739, 4744, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_5 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨9488, 9493, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_6 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨9493, 9498, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_7 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨9498, 9503, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_8 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨9503, 9508, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_9 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨9508, 9513, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_10 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨9513, 9518, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_11 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨9518, 9523, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_12 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨9523, 9528, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_13 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨9528, 9533, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_14 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨9533, 9538, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_15 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨9538, 9543, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_16 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨9543, 9553, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_17 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨9553, 9563, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_18 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨9563, 9573, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_19 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨9573, 9583, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_20 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨19166, 19181, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od3_g0_21 :
    b6r3a_07bbbba_odBoxOk 3
      ⟨19181, 19196, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r3a_07bbbba_od3_g0_boxes : List OddFastBox :=
  [⟨4719, 4724, 1024, 50, 15, 1, false⟩, ⟨4724, 4729, 1024, 50, 16, 1, false⟩,
   ⟨4729, 4734, 1024, 50, 16, 1, false⟩, ⟨4734, 4739, 1024, 50, 16, 1, false⟩,
   ⟨4739, 4744, 1024, 50, 17, 1, false⟩, ⟨9488, 9493, 2048, 50, 15, 1, false⟩,
   ⟨9493, 9498, 2048, 50, 15, 1, false⟩, ⟨9498, 9503, 2048, 50, 15, 1, false⟩,
   ⟨9503, 9508, 2048, 50, 15, 1, false⟩, ⟨9508, 9513, 2048, 50, 15, 1, false⟩,
   ⟨9513, 9518, 2048, 50, 15, 1, false⟩, ⟨9518, 9523, 2048, 50, 15, 1, false⟩,
   ⟨9523, 9528, 2048, 50, 15, 1, false⟩, ⟨9528, 9533, 2048, 50, 15, 1, false⟩,
   ⟨9533, 9538, 2048, 50, 15, 1, false⟩, ⟨9538, 9543, 2048, 50, 15, 1, false⟩,
   ⟨9543, 9553, 2048, 50, 18, 1, false⟩, ⟨9553, 9563, 2048, 50, 16, 1, false⟩,
   ⟨9563, 9573, 2048, 50, 16, 1, false⟩, ⟨9573, 9583, 2048, 50, 16, 1, false⟩,
   ⟨19166, 19181, 4096, 50, 15, 1, false⟩, ⟨19181, 19196, 4096, 50, 14, 1, false⟩]
private theorem b6r3a_07bbbba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 3 48 1 19196 4096 4719 1024 b6r3a_07bbbba_od3_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od3_g0_21 <|
  checkOddSegFast_nil (by decide)

private theorem b6r3a_07bbbba_od3_g0 :
    OnRect 82825 82832 223820 223830 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_07bbbba_alpha 48 1 3
        4719 1024 19196 4096) :=
  b6r3a_07bbbba_gOddSeg 3 4719 1024 (by decide) 19196 4096 (by decide)
    b6r3a_07bbbba_od3_g0_boxes rfl b6r3a_07bbbba_od3_g0_ok

private theorem b6r3a_07bbbba_od4_g0_0 :
    b6r3a_07bbbba_odBoxOk 4
      ⟨1565, 1566, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od4_g0_1 :
    b6r3a_07bbbba_odBoxOk 4
      ⟨1566, 1567, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od4_g0_2 :
    b6r3a_07bbbba_odBoxOk 4
      ⟨1567, 1568, 256, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od4_g0_3 :
    b6r3a_07bbbba_odBoxOk 4
      ⟨1568, 1569, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od4_g0_4 :
    b6r3a_07bbbba_odBoxOk 4
      ⟨1569, 1570, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od4_g0_5 :
    b6r3a_07bbbba_odBoxOk 4
      ⟨1570, 1571, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od4_g0_6 :
    b6r3a_07bbbba_odBoxOk 4
      ⟨1571, 1573, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r3a_07bbbba_od4_g0_boxes : List OddFastBox :=
  [⟨1565, 1566, 256, 48, 15, 1, false⟩, ⟨1566, 1567, 256, 48, 16, 1, false⟩,
   ⟨1567, 1568, 256, 48, 17, 1, false⟩, ⟨1568, 1569, 256, 48, 16, 1, false⟩,
   ⟨1569, 1570, 256, 48, 15, 1, false⟩, ⟨1570, 1571, 256, 48, 14, 1, false⟩,
   ⟨1571, 1573, 256, 42, 15, 1, false⟩]
private theorem b6r3a_07bbbba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 4 48 1 1573 256 1565 256 b6r3a_07bbbba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od4_g0_6 <|
  checkOddSegFast_nil (by decide)

private theorem b6r3a_07bbbba_od4_g0 :
    OnRect 82825 82832 223820 223830 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_07bbbba_alpha 48 1 4
        1565 256 1573 256) :=
  b6r3a_07bbbba_gOddSeg 4 1565 256 (by decide) 1573 256 (by decide)
    b6r3a_07bbbba_od4_g0_boxes rfl b6r3a_07bbbba_od4_g0_ok

private theorem b6r3a_07bbbba_od6_g0_0 :
    b6r3a_07bbbba_odBoxOk 6
      ⟨8135, 8139, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od6_g0_1 :
    b6r3a_07bbbba_odBoxOk 6
      ⟨8139, 8141, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od6_g0_2 :
    b6r3a_07bbbba_odBoxOk 6
      ⟨8141, 8143, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od6_g0_3 :
    b6r3a_07bbbba_odBoxOk 6
      ⟨8143, 8147, 1024, 47, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od6_g0_4 :
    b6r3a_07bbbba_odBoxOk 6
      ⟨8147, 8151, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r3a_07bbbba_od6_g0_boxes : List OddFastBox :=
  [⟨8135, 8139, 1024, 47, 15, 1, false⟩, ⟨8139, 8141, 1024, 47, 15, 1, false⟩,
   ⟨8141, 8143, 1024, 47, 15, 1, false⟩, ⟨8143, 8147, 1024, 47, 16, 1, false⟩,
   ⟨8147, 8151, 1024, 47, 14, 1, false⟩]
private theorem b6r3a_07bbbba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 6 48 1 8151 1024 8135 1024 b6r3a_07bbbba_od6_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_07bbbba_od6_g0_4 <|
  checkOddSegFast_nil (by decide)

private theorem b6r3a_07bbbba_od6_g0 :
    OnRect 82825 82832 223820 223830 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_07bbbba_alpha 48 1 6
        8135 1024 8151 1024) :=
  b6r3a_07bbbba_gOddSeg 6 8135 1024 (by decide) 8151 1024 (by decide)
    b6r3a_07bbbba_od6_g0_boxes rfl b6r3a_07bbbba_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
