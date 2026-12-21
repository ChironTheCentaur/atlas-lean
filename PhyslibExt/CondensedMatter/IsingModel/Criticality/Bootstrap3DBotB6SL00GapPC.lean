/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL00Core

/-!
# Tile-level gap boxes for `b6sl_00` (windows the parent `pcp032` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6sl_00_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6sl_00_m11 b6sl_00_m12 b6sl_00_m22
      b6sl_00_m11Col b6sl_00_m12Col b6sl_00_m22Col
      b6sl_00_hsI b6sl_00_hσI b6sl_00_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 10354 10361 27930 27935 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6sl_00_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6sl_00_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6sl_00_m11 b6sl_00_m12 b6sl_00_m22
    b6sl_00_m11Col b6sl_00_m12Col b6sl_00_m22Col
    (by decide) (by decide) (by decide) b6sl_00_mat_ok
    b6sl_00_m11Col_ok b6sl_00_m12Col_ok b6sl_00_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6sl_00_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6sl_00_pPos b6sl_00_pNeg
      b6sl_00_pPosCol b6sl_00_pNegCol
      10354 10361 27930 27935 20000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 10354 10361 27930 27935 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sl_00_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6sl_00_δ0I.Mem s35_scale
      (((27930 + 27935 - (10354 + 10361) : ℤ) : ℝ) / ((2 * 20000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6sl_00_hδI.Mem s35_scale
      (((27935 - 27930 + (10361 - 10354) : ℤ) : ℝ) / ((2 * 20000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6sl_00_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6sl_00_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6sl_00_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6sl_00_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6sl_00_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6sl_00_psi_ok
    b6sl_00_pPosCol_ok b6sl_00_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6sl_00_od0_g0_0 :
    b6sl_00_odBoxOk 0
      ⟨384, 385, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od0_g0_1 :
    b6sl_00_odBoxOk 0
      ⟨385, 386, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private def b6sl_00_od0_g0_boxes : List OddFastBox :=
  [⟨384, 385, 128, 45, 14, 1, false⟩, ⟨385, 386, 128, 45, 10, 1, false⟩]
private theorem b6sl_00_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sl_00_pPos b6sl_00_pNeg b6sl_00_pPosCol b6sl_00_pNegCol
      10354 10361 27930 27935 20000 0 48 1 386 128 384 128 b6sl_00_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6sl_00_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_00_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6sl_00_od0_g0 :
    OnRect 10354 10361 27930 27935 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sl_00_alpha 48 1 0
        384 128 386 128) :=
  b6sl_00_gOddSeg 0 384 128 (by decide) 386 128 (by decide)
    b6sl_00_od0_g0_boxes rfl b6sl_00_od0_g0_ok

private theorem b6sl_00_od1_g0_0 :
    b6sl_00_odBoxOk 1
      ⟨256, 257, 128, 46, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od1_g0_1 :
    b6sl_00_odBoxOk 1
      ⟨257, 258, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private def b6sl_00_od1_g0_boxes : List OddFastBox :=
  [⟨256, 257, 128, 46, 16, 1, true⟩, ⟨257, 258, 128, 46, 10, 1, true⟩]
private theorem b6sl_00_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sl_00_pPos b6sl_00_pNeg b6sl_00_pPosCol b6sl_00_pNegCol
      10354 10361 27930 27935 20000 1 48 1 258 128 256 128 b6sl_00_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6sl_00_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_00_od1_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6sl_00_od1_g0 :
    OnRect 10354 10361 27930 27935 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sl_00_alpha 48 1 1
        256 128 258 128) :=
  b6sl_00_gOddSeg 1 256 128 (by decide) 258 128 (by decide)
    b6sl_00_od1_g0_boxes rfl b6sl_00_od1_g0_ok

private theorem b6sl_00_od2_g0_0 :
    b6sl_00_odBoxOk 2
      ⟨1020, 1023, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od2_g0_1 :
    b6sl_00_odBoxOk 2
      ⟨1023, 1026, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od2_g0_2 :
    b6sl_00_odBoxOk 2
      ⟨1026, 1029, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od2_g0_3 :
    b6sl_00_odBoxOk 2
      ⟨1029, 1032, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private def b6sl_00_od2_g0_boxes : List OddFastBox :=
  [⟨1020, 1023, 256, 45, 15, 1, false⟩, ⟨1023, 1026, 256, 45, 15, 1, false⟩,
   ⟨1026, 1029, 256, 44, 15, 1, false⟩, ⟨1029, 1032, 256, 44, 15, 1, false⟩]
private theorem b6sl_00_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sl_00_pPos b6sl_00_pNeg b6sl_00_pPosCol b6sl_00_pNegCol
      10354 10361 27930 27935 20000 2 48 1 1032 256 1020 256 b6sl_00_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6sl_00_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_00_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_00_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_00_od2_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6sl_00_od2_g0 :
    OnRect 10354 10361 27930 27935 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sl_00_alpha 48 1 2
        1020 256 1032 256) :=
  b6sl_00_gOddSeg 2 1020 256 (by decide) 1032 256 (by decide)
    b6sl_00_od2_g0_boxes rfl b6sl_00_od2_g0_ok

private theorem b6sl_00_od4_g0_0 :
    b6sl_00_odBoxOk 4
      ⟨6283, 6291, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od4_g0_1 :
    b6sl_00_odBoxOk 4
      ⟨6291, 6299, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def b6sl_00_od4_g0_boxes : List OddFastBox :=
  [⟨6283, 6291, 1024, 42, 13, 1, false⟩, ⟨6291, 6299, 1024, 42, 13, 1, false⟩]
private theorem b6sl_00_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sl_00_pPos b6sl_00_pNeg b6sl_00_pPosCol b6sl_00_pNegCol
      10354 10361 27930 27935 20000 4 48 1 6299 1024 6283 1024 b6sl_00_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6sl_00_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_00_od4_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6sl_00_od4_g0 :
    OnRect 10354 10361 27930 27935 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sl_00_alpha 48 1 4
        6283 1024 6299 1024) :=
  b6sl_00_gOddSeg 4 6283 1024 (by decide) 6299 1024 (by decide)
    b6sl_00_od4_g0_boxes rfl b6sl_00_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
