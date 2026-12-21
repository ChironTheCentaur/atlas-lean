/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL03Core

/-!
# Tile-level gap boxes for `b6sl_03` (windows the parent `pcp032` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6sl_03_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 10361 10368 27935 27940 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6sl_03_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6sl_03_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
    b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
    (by decide) (by decide) (by decide) b6sl_03_mat_ok
    b6sl_03_m11Col_ok b6sl_03_m12Col_ok b6sl_03_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6sl_03_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6sl_03_pPos b6sl_03_pNeg
      b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 10361 10368 27935 27940 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sl_03_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6sl_03_δ0I.Mem s35_scale
      (((27935 + 27940 - (10361 + 10368) : ℤ) : ℝ) / ((2 * 20000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6sl_03_hδI.Mem s35_scale
      (((27940 - 27935 + (10368 - 10361) : ℤ) : ℝ) / ((2 * 20000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6sl_03_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6sl_03_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6sl_03_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6sl_03_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6sl_03_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6sl_03_psi_ok
    b6sl_03_pPosCol_ok b6sl_03_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6sl_03_od0_g0_0 :
    b6sl_03_odBoxOk 0
      ⟨768, 769, 256, 51, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od0_g0_1 :
    b6sl_03_odBoxOk 0
      ⟨769, 771, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od0_g0_2 :
    b6sl_03_odBoxOk 0
      ⟨771, 772, 256, 51, 9, 1, false⟩ = true := by
  decide +kernel
private def b6sl_03_od0_g0_boxes : List OddFastBox :=
  [⟨768, 769, 256, 51, 18, 1, false⟩, ⟨769, 771, 256, 45, 11, 1, false⟩,
   ⟨771, 772, 256, 51, 9, 1, false⟩]
private theorem b6sl_03_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 0 48 1 772 256 768 256 b6sl_03_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6sl_03_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_03_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_03_od0_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem b6sl_03_od0_g0 :
    OnRect 10361 10368 27935 27940 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sl_03_alpha 48 1 0
        768 256 772 256) :=
  b6sl_03_gOddSeg 0 768 256 (by decide) 772 256 (by decide)
    b6sl_03_od0_g0_boxes rfl b6sl_03_od0_g0_ok

private theorem b6sl_03_od1_g0_0 :
    b6sl_03_odBoxOk 1
      ⟨1024, 1025, 512, 52, 18, 4, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_g0_1 :
    b6sl_03_odBoxOk 1
      ⟨1025, 1027, 512, 52, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_g0_2 :
    b6sl_03_odBoxOk 1
      ⟨1027, 1031, 512, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_g0_3 :
    b6sl_03_odBoxOk 1
      ⟨1031, 1032, 512, 52, 8, 1, true⟩ = true := by
  decide +kernel
private def b6sl_03_od1_g0_boxes : List OddFastBox :=
  [⟨1024, 1025, 512, 52, 18, 4, true⟩, ⟨1025, 1027, 512, 52, 11, 1, true⟩,
   ⟨1027, 1031, 512, 46, 10, 1, true⟩, ⟨1031, 1032, 512, 52, 8, 1, true⟩]
private theorem b6sl_03_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 1 48 1 1032 512 1024 512 b6sl_03_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6sl_03_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_03_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_03_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_03_od1_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6sl_03_od1_g0 :
    OnRect 10361 10368 27935 27940 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sl_03_alpha 48 1 1
        1024 512 1032 512) :=
  b6sl_03_gOddSeg 1 1024 512 (by decide) 1032 512 (by decide)
    b6sl_03_od1_g0_boxes rfl b6sl_03_od1_g0_ok

private theorem b6sl_03_od2_g0_0 :
    b6sl_03_odBoxOk 2
      ⟨2040, 2043, 512, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_g0_1 :
    b6sl_03_odBoxOk 2
      ⟨2043, 2046, 512, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_g0_2 :
    b6sl_03_odBoxOk 2
      ⟨2046, 2049, 512, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_g0_3 :
    b6sl_03_odBoxOk 2
      ⟨2049, 2052, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_g0_4 :
    b6sl_03_odBoxOk 2
      ⟨2052, 2055, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_g0_5 :
    b6sl_03_odBoxOk 2
      ⟨2055, 2058, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_g0_6 :
    b6sl_03_odBoxOk 2
      ⟨2058, 2061, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_g0_7 :
    b6sl_03_odBoxOk 2
      ⟨2061, 2064, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private def b6sl_03_od2_g0_boxes : List OddFastBox :=
  [⟨2040, 2043, 512, 51, 15, 1, false⟩, ⟨2043, 2046, 512, 51, 15, 1, false⟩,
   ⟨2046, 2049, 512, 51, 15, 1, false⟩, ⟨2049, 2052, 512, 50, 15, 1, false⟩,
   ⟨2052, 2055, 512, 50, 15, 1, false⟩, ⟨2055, 2058, 512, 50, 15, 1, false⟩,
   ⟨2058, 2061, 512, 50, 15, 1, false⟩, ⟨2061, 2064, 512, 50, 15, 1, false⟩]
private theorem b6sl_03_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 2 48 1 2064 512 2040 512 b6sl_03_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6sl_03_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_03_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_03_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_03_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_03_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_03_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_03_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_03_od2_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6sl_03_od2_g0 :
    OnRect 10361 10368 27935 27940 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sl_03_alpha 48 1 2
        2040 512 2064 512) :=
  b6sl_03_gOddSeg 2 2040 512 (by decide) 2064 512 (by decide)
    b6sl_03_od2_g0_boxes rfl b6sl_03_od2_g0_ok

private theorem b6sl_03_od4_g0_0 :
    b6sl_03_odBoxOk 4
      ⟨6283, 6287, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od4_g0_1 :
    b6sl_03_odBoxOk 4
      ⟨6287, 6291, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od4_g0_2 :
    b6sl_03_odBoxOk 4
      ⟨6291, 6295, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od4_g0_3 :
    b6sl_03_odBoxOk 4
      ⟨6295, 6299, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private def b6sl_03_od4_g0_boxes : List OddFastBox :=
  [⟨6283, 6287, 1024, 48, 15, 1, false⟩, ⟨6287, 6291, 1024, 48, 15, 1, false⟩,
   ⟨6291, 6295, 1024, 48, 15, 1, false⟩, ⟨6295, 6299, 1024, 48, 14, 1, false⟩]
private theorem b6sl_03_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 4 48 1 6299 1024 6283 1024 b6sl_03_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6sl_03_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_03_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_03_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_03_od4_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6sl_03_od4_g0 :
    OnRect 10361 10368 27935 27940 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sl_03_alpha 48 1 4
        6283 1024 6299 1024) :=
  b6sl_03_gOddSeg 4 6283 1024 (by decide) 6299 1024 (by decide)
    b6sl_03_od4_g0_boxes rfl b6sl_03_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
