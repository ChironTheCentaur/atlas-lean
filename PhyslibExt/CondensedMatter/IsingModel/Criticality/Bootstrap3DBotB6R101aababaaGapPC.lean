/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R101aababaaCore

/-!
# Tile-level gap boxes for `b6r1_01aababaa` (windows the parent `pcp011` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r1_01aababaa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r1_01aababaa_m11 b6r1_01aababaa_m12
        b6r1_01aababaa_m22
      b6r1_01aababaa_m11Col b6r1_01aababaa_m12Col b6r1_01aababaa_m22Col
      b6r1_01aababaa_hsI b6r1_01aababaa_hσI b6r1_01aababaa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 82720 82727 223580 223590 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r1_01aababaa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r1_01aababaa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r1_01aababaa_m11 b6r1_01aababaa_m12 b6r1_01aababaa_m22
    b6r1_01aababaa_m11Col b6r1_01aababaa_m12Col b6r1_01aababaa_m22Col
    (by decide) (by decide) (by decide) b6r1_01aababaa_mat_ok
    b6r1_01aababaa_m11Col_ok b6r1_01aababaa_m12Col_ok b6r1_01aababaa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r1_01aababaa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r1_01aababaa_pPos b6r1_01aababaa_pNeg
      b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 82720 82727 223580 223590 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_01aababaa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r1_01aababaa_δ0I.Mem s35_scale
      (((223580 + 223590 - (82720 + 82727) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r1_01aababaa_hδI.Mem s35_scale
      (((223590 - 223580 + (82727 - 82720) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r1_01aababaa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r1_01aababaa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r1_01aababaa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r1_01aababaa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide)
      b6r1_01aababaa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r1_01aababaa_psi_ok
    b6r1_01aababaa_pPosCol_ok b6r1_01aababaa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r1_01aababaa_ev2_g0_0 :
    b6r1_01aababaa_evBoxOk 2
      ⟨384, 385, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_ev2_g0_1 :
    b6r1_01aababaa_evBoxOk 2
      ⟨385, 386, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private def b6r1_01aababaa_ev2_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 7, 1⟩, ⟨385, 386, 128, 23, 7, 1⟩]
private theorem b6r1_01aababaa_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_m11 b6r1_01aababaa_m12 b6r1_01aababaa_m22
      b6r1_01aababaa_m11Col b6r1_01aababaa_m12Col b6r1_01aababaa_m22Col
      b6r1_01aababaa_hsI b6r1_01aababaa_hσI b6r1_01aababaa_heI
      2 48 1 386 128 384 128 b6r1_01aababaa_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r1_01aababaa_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r1_01aababaa_ev2_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r1_01aababaa_ev2_g0 :
    OnRect 82720 82727 223580 223590 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r1_01aababaa_alpha 48 1 2
        384 128 386 128) :=
  b6r1_01aababaa_gEvenSeg 2 384 128 (by decide) 386 128 (by decide)
    b6r1_01aababaa_ev2_g0_boxes rfl b6r1_01aababaa_ev2_g0_ok

private theorem b6r1_01aababaa_ev4_g0_0 :
    b6r1_01aababaa_evBoxOk 4
      ⟨2560, 2561, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_ev4_g0_1 :
    b6r1_01aababaa_evBoxOk 4
      ⟨2561, 2563, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_ev4_g0_2 :
    b6r1_01aababaa_evBoxOk 4
      ⟨2563, 2565, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_ev4_g0_3 :
    b6r1_01aababaa_evBoxOk 4
      ⟨2565, 2568, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private def b6r1_01aababaa_ev4_g0_boxes : List EvenFastBox :=
  [⟨2560, 2561, 512, 26, 8, 1⟩, ⟨2561, 2563, 512, 26, 7, 1⟩, ⟨2563, 2565, 512, 26, 7, 1⟩,
   ⟨2565, 2568, 512, 26, 7, 1⟩]
private theorem b6r1_01aababaa_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_m11 b6r1_01aababaa_m12 b6r1_01aababaa_m22
      b6r1_01aababaa_m11Col b6r1_01aababaa_m12Col b6r1_01aababaa_m22Col
      b6r1_01aababaa_hsI b6r1_01aababaa_hσI b6r1_01aababaa_heI
      4 48 1 2568 512 2560 512 b6r1_01aababaa_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r1_01aababaa_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r1_01aababaa_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r1_01aababaa_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r1_01aababaa_ev4_g0_3 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r1_01aababaa_ev4_g0 :
    OnRect 82720 82727 223580 223590 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r1_01aababaa_alpha 48 1 4
        2560 512 2568 512) :=
  b6r1_01aababaa_gEvenSeg 4 2560 512 (by decide) 2568 512 (by decide)
    b6r1_01aababaa_ev4_g0_boxes rfl b6r1_01aababaa_ev4_g0_ok

private theorem b6r1_01aababaa_od0_g0_0 :
    b6r1_01aababaa_odBoxOk 0
      ⟨192, 193, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_01aababaa_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 13, 1, false⟩]
private theorem b6r1_01aababaa_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 0 48 1 193 64 192 64 b6r1_01aababaa_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_01aababaa_od0_g0 :
    OnRect 82720 82727 223580 223590 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_01aababaa_alpha 48 1 0
        192 64 193 64) :=
  b6r1_01aababaa_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    b6r1_01aababaa_od0_g0_boxes rfl b6r1_01aababaa_od0_g0_ok

private theorem b6r1_01aababaa_od0_g1_0 :
    b6r1_01aababaa_odBoxOk 0
      ⟨6599, 6615, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_01aababaa_od0_g1_boxes : List OddFastBox :=
  [⟨6599, 6615, 1024, 42, 13, 1, false⟩]
private theorem b6r1_01aababaa_od0_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 0 48 1 6615 1024 6599 1024 b6r1_01aababaa_od0_g1_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od0_g1_0 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_01aababaa_od0_g1 :
    OnRect 82720 82727 223580 223590 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_01aababaa_alpha 48 1 0
        6599 1024 6615 1024) :=
  b6r1_01aababaa_gOddSeg 0 6599 1024 (by decide) 6615 1024 (by decide)
    b6r1_01aababaa_od0_g1_boxes rfl b6r1_01aababaa_od0_g1_ok

private theorem b6r1_01aababaa_od1_g0_0 :
    b6r1_01aababaa_odBoxOk 1
      ⟨128, 129, 64, 46, 16, 1, true⟩ = true := by
  decide +kernel
private def b6r1_01aababaa_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 16, 1, true⟩]
private theorem b6r1_01aababaa_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 1 48 1 129 64 128 64 b6r1_01aababaa_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_01aababaa_od1_g0 :
    OnRect 82720 82727 223580 223590 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_01aababaa_alpha 48 1 1
        128 64 129 64) :=
  b6r1_01aababaa_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    b6r1_01aababaa_od1_g0_boxes rfl b6r1_01aababaa_od1_g0_ok

private theorem b6r1_01aababaa_od2_g0_0 :
    b6r1_01aababaa_odBoxOk 2
      ⟨2075, 2084, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g0_1 :
    b6r1_01aababaa_odBoxOk 2
      ⟨2084, 2093, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g0_2 :
    b6r1_01aababaa_odBoxOk 2
      ⟨2093, 2102, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g0_3 :
    b6r1_01aababaa_odBoxOk 2
      ⟨2102, 2111, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g0_4 :
    b6r1_01aababaa_odBoxOk 2
      ⟨2111, 2120, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g0_5 :
    b6r1_01aababaa_odBoxOk 2
      ⟨2120, 2129, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g0_6 :
    b6r1_01aababaa_odBoxOk 2
      ⟨2129, 2138, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g0_7 :
    b6r1_01aababaa_odBoxOk 2
      ⟨2138, 2147, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_01aababaa_od2_g0_boxes : List OddFastBox :=
  [⟨2075, 2084, 512, 44, 13, 1, false⟩, ⟨2084, 2093, 512, 44, 14, 1, false⟩,
   ⟨2093, 2102, 512, 44, 14, 1, false⟩, ⟨2102, 2111, 512, 44, 14, 1, false⟩,
   ⟨2111, 2120, 512, 44, 14, 1, false⟩, ⟨2120, 2129, 512, 44, 14, 1, false⟩,
   ⟨2129, 2138, 512, 44, 13, 1, false⟩, ⟨2138, 2147, 512, 44, 13, 1, false⟩]
private theorem b6r1_01aababaa_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 2 48 1 2147 512 2075 512 b6r1_01aababaa_od2_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_01aababaa_od2_g0 :
    OnRect 82720 82727 223580 223590 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_01aababaa_alpha 48 1 2
        2075 512 2147 512) :=
  b6r1_01aababaa_gOddSeg 2 2075 512 (by decide) 2147 512 (by decide)
    b6r1_01aababaa_od2_g0_boxes rfl b6r1_01aababaa_od2_g0_ok

private theorem b6r1_01aababaa_od2_g1_0 :
    b6r1_01aababaa_odBoxOk 2
      ⟨5848, 5859, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g1_1 :
    b6r1_01aababaa_odBoxOk 2
      ⟨5859, 5870, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g1_2 :
    b6r1_01aababaa_odBoxOk 2
      ⟨5870, 5881, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g1_3 :
    b6r1_01aababaa_odBoxOk 2
      ⟨5881, 5892, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g1_4 :
    b6r1_01aababaa_odBoxOk 2
      ⟨5892, 5903, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g1_5 :
    b6r1_01aababaa_odBoxOk 2
      ⟨5903, 5914, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g1_6 :
    b6r1_01aababaa_odBoxOk 2
      ⟨5914, 5925, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g1_7 :
    b6r1_01aababaa_odBoxOk 2
      ⟨5925, 5936, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g1_8 :
    b6r1_01aababaa_odBoxOk 2
      ⟨5936, 5947, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g1_9 :
    b6r1_01aababaa_odBoxOk 2
      ⟨5947, 5958, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g1_10 :
    b6r1_01aababaa_odBoxOk 2
      ⟨5958, 5969, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g1_11 :
    b6r1_01aababaa_odBoxOk 2
      ⟨5969, 5980, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g1_12 :
    b6r1_01aababaa_odBoxOk 2
      ⟨5980, 5991, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g1_13 :
    b6r1_01aababaa_odBoxOk 2
      ⟨5991, 6002, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g1_14 :
    b6r1_01aababaa_odBoxOk 2
      ⟨6002, 6013, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_g1_15 :
    b6r1_01aababaa_odBoxOk 2
      ⟨6013, 6024, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def b6r1_01aababaa_od2_g1_boxes : List OddFastBox :=
  [⟨5848, 5859, 1024, 43, 13, 1, false⟩, ⟨5859, 5870, 1024, 43, 13, 1, false⟩,
   ⟨5870, 5881, 1024, 43, 13, 1, false⟩, ⟨5881, 5892, 1024, 43, 13, 1, false⟩,
   ⟨5892, 5903, 1024, 43, 13, 1, false⟩, ⟨5903, 5914, 1024, 43, 13, 1, false⟩,
   ⟨5914, 5925, 1024, 43, 13, 1, false⟩, ⟨5925, 5936, 1024, 43, 13, 1, false⟩,
   ⟨5936, 5947, 1024, 43, 13, 1, false⟩, ⟨5947, 5958, 1024, 43, 13, 1, false⟩,
   ⟨5958, 5969, 1024, 43, 13, 1, false⟩, ⟨5969, 5980, 1024, 43, 13, 1, false⟩,
   ⟨5980, 5991, 1024, 43, 13, 1, false⟩, ⟨5991, 6002, 1024, 43, 13, 1, false⟩,
   ⟨6002, 6013, 1024, 43, 13, 1, false⟩, ⟨6013, 6024, 1024, 43, 12, 1, false⟩]
private theorem b6r1_01aababaa_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 2 48 1 6024 1024 5848 1024 b6r1_01aababaa_od2_g1_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od2_g1_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_01aababaa_od2_g1 :
    OnRect 82720 82727 223580 223590 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_01aababaa_alpha 48 1 2
        5848 1024 6024 1024) :=
  b6r1_01aababaa_gOddSeg 2 5848 1024 (by decide) 6024 1024 (by decide)
    b6r1_01aababaa_od2_g1_boxes rfl b6r1_01aababaa_od2_g1_ok

private theorem b6r1_01aababaa_od3_g0_0 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4690, 4699, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_g0_1 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4699, 4708, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_g0_2 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4708, 4717, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_g0_3 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4717, 4726, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_g0_4 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4726, 4735, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_g0_5 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4735, 4744, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_g0_6 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4744, 4753, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_g0_7 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4753, 4762, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_g0_8 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4762, 4771, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_g0_9 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4771, 4780, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_g0_10 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4780, 4789, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_g0_11 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4789, 4798, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_g0_12 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4798, 4807, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_g0_13 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4807, 4816, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_g0_14 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4816, 4825, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_g0_15 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4825, 4834, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r1_01aababaa_od3_g0_boxes : List OddFastBox :=
  [⟨4690, 4699, 1024, 44, 14, 1, false⟩, ⟨4699, 4708, 1024, 44, 14, 1, false⟩,
   ⟨4708, 4717, 1024, 44, 15, 1, false⟩, ⟨4717, 4726, 1024, 44, 15, 1, false⟩,
   ⟨4726, 4735, 1024, 44, 15, 1, false⟩, ⟨4735, 4744, 1024, 44, 16, 1, false⟩,
   ⟨4744, 4753, 1024, 44, 16, 1, false⟩, ⟨4753, 4762, 1024, 44, 16, 1, false⟩,
   ⟨4762, 4771, 1024, 44, 16, 1, false⟩, ⟨4771, 4780, 1024, 44, 15, 1, false⟩,
   ⟨4780, 4789, 1024, 44, 15, 1, false⟩, ⟨4789, 4798, 1024, 44, 15, 1, false⟩,
   ⟨4798, 4807, 1024, 44, 14, 1, false⟩, ⟨4807, 4816, 1024, 44, 14, 1, false⟩,
   ⟨4816, 4825, 1024, 44, 14, 1, false⟩, ⟨4825, 4834, 1024, 44, 14, 1, false⟩]
private theorem b6r1_01aababaa_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 3 48 1 4834 1024 4690 1024 b6r1_01aababaa_od3_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od3_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_01aababaa_od3_g0 :
    OnRect 82720 82727 223580 223590 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_01aababaa_alpha 48 1 3
        4690 1024 4834 1024) :=
  b6r1_01aababaa_gOddSeg 3 4690 1024 (by decide) 4834 1024 (by decide)
    b6r1_01aababaa_od3_g0_boxes rfl b6r1_01aababaa_od3_g0_ok

private theorem b6r1_01aababaa_od4_g0_0 :
    b6r1_01aababaa_odBoxOk 4
      ⟨3129, 3135, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od4_g0_1 :
    b6r1_01aababaa_odBoxOk 4
      ⟨3135, 3141, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od4_g0_2 :
    b6r1_01aababaa_odBoxOk 4
      ⟨3141, 3147, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od4_g0_3 :
    b6r1_01aababaa_odBoxOk 4
      ⟨3147, 3153, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_01aababaa_od4_g0_boxes : List OddFastBox :=
  [⟨3129, 3135, 512, 42, 13, 1, false⟩, ⟨3135, 3141, 512, 42, 14, 1, false⟩,
   ⟨3141, 3147, 512, 42, 13, 1, false⟩, ⟨3147, 3153, 512, 42, 13, 1, false⟩]
private theorem b6r1_01aababaa_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 4 48 1 3153 512 3129 512 b6r1_01aababaa_od4_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od4_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_01aababaa_od4_g0 :
    OnRect 82720 82727 223580 223590 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_01aababaa_alpha 48 1 4
        3129 512 3153 512) :=
  b6r1_01aababaa_gOddSeg 4 3129 512 (by decide) 3153 512 (by decide)
    b6r1_01aababaa_od4_g0_boxes rfl b6r1_01aababaa_od4_g0_ok

private theorem b6r1_01aababaa_od5_g0_0 :
    b6r1_01aababaa_odBoxOk 5
      ⟨6724, 6733, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g0_1 :
    b6r1_01aababaa_odBoxOk 5
      ⟨6733, 6742, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g0_2 :
    b6r1_01aababaa_odBoxOk 5
      ⟨6742, 6751, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g0_3 :
    b6r1_01aababaa_odBoxOk 5
      ⟨6751, 6760, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g0_4 :
    b6r1_01aababaa_odBoxOk 5
      ⟨6760, 6769, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g0_5 :
    b6r1_01aababaa_odBoxOk 5
      ⟨6769, 6778, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g0_6 :
    b6r1_01aababaa_odBoxOk 5
      ⟨6778, 6787, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g0_7 :
    b6r1_01aababaa_odBoxOk 5
      ⟨6787, 6796, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g0_8 :
    b6r1_01aababaa_odBoxOk 5
      ⟨6796, 6805, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g0_9 :
    b6r1_01aababaa_odBoxOk 5
      ⟨6805, 6814, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g0_10 :
    b6r1_01aababaa_odBoxOk 5
      ⟨6814, 6823, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g0_11 :
    b6r1_01aababaa_odBoxOk 5
      ⟨6823, 6832, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g0_12 :
    b6r1_01aababaa_odBoxOk 5
      ⟨6832, 6841, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g0_13 :
    b6r1_01aababaa_odBoxOk 5
      ⟨6841, 6850, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g0_14 :
    b6r1_01aababaa_odBoxOk 5
      ⟨6850, 6859, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g0_15 :
    b6r1_01aababaa_odBoxOk 5
      ⟨6859, 6868, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def b6r1_01aababaa_od5_g0_boxes : List OddFastBox :=
  [⟨6724, 6733, 1024, 42, 12, 1, false⟩, ⟨6733, 6742, 1024, 42, 12, 1, false⟩,
   ⟨6742, 6751, 1024, 42, 12, 1, false⟩, ⟨6751, 6760, 1024, 42, 12, 1, false⟩,
   ⟨6760, 6769, 1024, 42, 12, 1, false⟩, ⟨6769, 6778, 1024, 42, 12, 1, false⟩,
   ⟨6778, 6787, 1024, 42, 12, 1, false⟩, ⟨6787, 6796, 1024, 42, 12, 1, false⟩,
   ⟨6796, 6805, 1024, 42, 12, 1, false⟩, ⟨6805, 6814, 1024, 42, 12, 1, false⟩,
   ⟨6814, 6823, 1024, 42, 12, 1, false⟩, ⟨6823, 6832, 1024, 42, 12, 1, false⟩,
   ⟨6832, 6841, 1024, 42, 12, 1, false⟩, ⟨6841, 6850, 1024, 42, 12, 1, false⟩,
   ⟨6850, 6859, 1024, 42, 12, 1, false⟩, ⟨6859, 6868, 1024, 42, 12, 1, false⟩]
private theorem b6r1_01aababaa_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 5 48 1 6868 1024 6724 1024 b6r1_01aababaa_od5_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_01aababaa_od5_g0 :
    OnRect 82720 82727 223580 223590 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_01aababaa_alpha 48 1 5
        6724 1024 6868 1024) :=
  b6r1_01aababaa_gOddSeg 5 6724 1024 (by decide) 6868 1024 (by decide)
    b6r1_01aababaa_od5_g0_boxes rfl b6r1_01aababaa_od5_g0_ok

private theorem b6r1_01aababaa_od5_g1_0 :
    b6r1_01aababaa_odBoxOk 5
      ⟨7219, 7228, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g1_1 :
    b6r1_01aababaa_odBoxOk 5
      ⟨7228, 7237, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g1_2 :
    b6r1_01aababaa_odBoxOk 5
      ⟨7237, 7246, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g1_3 :
    b6r1_01aababaa_odBoxOk 5
      ⟨7246, 7255, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g1_4 :
    b6r1_01aababaa_odBoxOk 5
      ⟨7255, 7264, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g1_5 :
    b6r1_01aababaa_odBoxOk 5
      ⟨7264, 7273, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g1_6 :
    b6r1_01aababaa_odBoxOk 5
      ⟨7273, 7282, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g1_7 :
    b6r1_01aababaa_odBoxOk 5
      ⟨7282, 7291, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g1_8 :
    b6r1_01aababaa_odBoxOk 5
      ⟨7291, 7300, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g1_9 :
    b6r1_01aababaa_odBoxOk 5
      ⟨7300, 7309, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g1_10 :
    b6r1_01aababaa_odBoxOk 5
      ⟨7309, 7318, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g1_11 :
    b6r1_01aababaa_odBoxOk 5
      ⟨7318, 7327, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g1_12 :
    b6r1_01aababaa_odBoxOk 5
      ⟨7327, 7336, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g1_13 :
    b6r1_01aababaa_odBoxOk 5
      ⟨7336, 7345, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g1_14 :
    b6r1_01aababaa_odBoxOk 5
      ⟨7345, 7354, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_g1_15 :
    b6r1_01aababaa_odBoxOk 5
      ⟨7354, 7363, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def b6r1_01aababaa_od5_g1_boxes : List OddFastBox :=
  [⟨7219, 7228, 1024, 41, 12, 1, false⟩, ⟨7228, 7237, 1024, 41, 12, 1, false⟩,
   ⟨7237, 7246, 1024, 41, 12, 1, false⟩, ⟨7246, 7255, 1024, 41, 12, 1, false⟩,
   ⟨7255, 7264, 1024, 41, 12, 1, false⟩, ⟨7264, 7273, 1024, 41, 12, 1, false⟩,
   ⟨7273, 7282, 1024, 41, 12, 1, false⟩, ⟨7282, 7291, 1024, 41, 12, 1, false⟩,
   ⟨7291, 7300, 1024, 41, 12, 1, false⟩, ⟨7300, 7309, 1024, 41, 12, 1, false⟩,
   ⟨7309, 7318, 1024, 41, 12, 1, false⟩, ⟨7318, 7327, 1024, 41, 12, 1, false⟩,
   ⟨7327, 7336, 1024, 41, 12, 1, false⟩, ⟨7336, 7345, 1024, 41, 12, 1, false⟩,
   ⟨7345, 7354, 1024, 41, 12, 1, false⟩, ⟨7354, 7363, 1024, 41, 12, 1, false⟩]
private theorem b6r1_01aababaa_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 5 48 1 7363 1024 7219 1024 b6r1_01aababaa_od5_g1_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od5_g1_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_01aababaa_od5_g1 :
    OnRect 82720 82727 223580 223590 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_01aababaa_alpha 48 1 5
        7219 1024 7363 1024) :=
  b6r1_01aababaa_gOddSeg 5 7219 1024 (by decide) 7363 1024 (by decide)
    b6r1_01aababaa_od5_g1_boxes rfl b6r1_01aababaa_od5_g1_ok

private theorem b6r1_01aababaa_od6_g0_0 :
    b6r1_01aababaa_odBoxOk 6
      ⟨8109, 8125, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_g0_1 :
    b6r1_01aababaa_odBoxOk 6
      ⟨8125, 8141, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_01aababaa_od6_g0_boxes : List OddFastBox :=
  [⟨8109, 8125, 1024, 41, 13, 1, false⟩, ⟨8125, 8141, 1024, 41, 13, 1, false⟩]
private theorem b6r1_01aababaa_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 6 48 1 8141 1024 8109 1024 b6r1_01aababaa_od6_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od6_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_01aababaa_od6_g0 :
    OnRect 82720 82727 223580 223590 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_01aababaa_alpha 48 1 6
        8109 1024 8141 1024) :=
  b6r1_01aababaa_gOddSeg 6 8109 1024 (by decide) 8141 1024 (by decide)
    b6r1_01aababaa_od6_g0_boxes rfl b6r1_01aababaa_od6_g0_ok

private theorem b6r1_01aababaa_od7_g0_0 :
    b6r1_01aababaa_odBoxOk 7
      ⟨4547, 4555, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private def b6r1_01aababaa_od7_g0_boxes : List OddFastBox :=
  [⟨4547, 4555, 512, 40, 12, 1, false⟩]
private theorem b6r1_01aababaa_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 7 48 1 4555 512 4547 512 b6r1_01aababaa_od7_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od7_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_01aababaa_od7_g0 :
    OnRect 82720 82727 223580 223590 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_01aababaa_alpha 48 1 7
        4547 512 4555 512) :=
  b6r1_01aababaa_gOddSeg 7 4547 512 (by decide) 4555 512 (by decide)
    b6r1_01aababaa_od7_g0_boxes rfl b6r1_01aababaa_od7_g0_ok

private theorem b6r1_01aababaa_od8_g0_0 :
    b6r1_01aababaa_odBoxOk 8
      ⟨10387, 10403, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od8_g0_1 :
    b6r1_01aababaa_odBoxOk 8
      ⟨10403, 10419, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private def b6r1_01aababaa_od8_g0_boxes : List OddFastBox :=
  [⟨10387, 10403, 1024, 38, 11, 1, false⟩, ⟨10403, 10419, 1024, 38, 11, 1, false⟩]
private theorem b6r1_01aababaa_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 8 48 1 10419 1024 10387 1024 b6r1_01aababaa_od8_g0_boxes =
          true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_01aababaa_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_01aababaa_od8_g0 :
    OnRect 82720 82727 223580 223590 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_01aababaa_alpha 48 1 8
        10387 1024 10419 1024) :=
  b6r1_01aababaa_gOddSeg 8 10387 1024 (by decide) 10419 1024 (by decide)
    b6r1_01aababaa_od8_g0_boxes rfl b6r1_01aababaa_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
