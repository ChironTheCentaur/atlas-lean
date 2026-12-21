/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01bCore

/-!
# Tile-level gap boxes for `b6r7b_01b` (windows the parent `pcp038` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r7b_01b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r7b_01b_m11 b6r7b_01b_m12 b6r7b_01b_m22
      b6r7b_01b_m11Col b6r7b_01b_m12Col b6r7b_01b_m22Col
      b6r7b_01b_hsI b6r7b_01b_hσI b6r7b_01b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 103575 103610 279983 279996 200000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r7b_01b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r7b_01b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r7b_01b_m11 b6r7b_01b_m12 b6r7b_01b_m22
    b6r7b_01b_m11Col b6r7b_01b_m12Col b6r7b_01b_m22Col
    (by decide) (by decide) (by decide) b6r7b_01b_mat_ok
    b6r7b_01b_m11Col_ok b6r7b_01b_m12Col_ok b6r7b_01b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r7b_01b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r7b_01b_pPos b6r7b_01b_pNeg
      b6r7b_01b_pPosCol b6r7b_01b_pNegCol
      103575 103610 279983 279996 200000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 103575 103610 279983 279996 200000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r7b_01b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r7b_01b_δ0I.Mem s35_scale
      (((279983 + 279996 - (103575 + 103610) : ℤ) : ℝ) / ((2 * 200000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r7b_01b_hδI.Mem s35_scale
      (((279996 - 279983 + (103610 - 103575) : ℤ) : ℝ) / ((2 * 200000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r7b_01b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r7b_01b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r7b_01b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r7b_01b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r7b_01b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r7b_01b_psi_ok
    b6r7b_01b_pPosCol_ok b6r7b_01b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r7b_01b_od0_g0_0 :
    b6r7b_01b_odBoxOk 0
      ⟨384, 385, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01b_od0_g0_1 :
    b6r7b_01b_odBoxOk 0
      ⟨385, 386, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private def b6r7b_01b_od0_g0_boxes : List OddFastBox :=
  [⟨384, 385, 128, 45, 13, 1, false⟩, ⟨385, 386, 128, 45, 10, 1, false⟩]
private theorem b6r7b_01b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r7b_01b_pPos b6r7b_01b_pNeg b6r7b_01b_pPosCol b6r7b_01b_pNegCol
      103575 103610 279983 279996 200000 0 48 1 386 128 384 128 b6r7b_01b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r7b_01b_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_01b_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r7b_01b_od0_g0 :
    OnRect 103575 103610 279983 279996 200000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r7b_01b_alpha 48 1 0
        384 128 386 128) :=
  b6r7b_01b_gOddSeg 0 384 128 (by decide) 386 128 (by decide)
    b6r7b_01b_od0_g0_boxes rfl b6r7b_01b_od0_g0_ok

private theorem b6r7b_01b_od1_g0_0 :
    b6r7b_01b_odBoxOk 1
      ⟨256, 257, 128, 46, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_01b_od1_g0_1 :
    b6r7b_01b_odBoxOk 1
      ⟨257, 258, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private def b6r7b_01b_od1_g0_boxes : List OddFastBox :=
  [⟨256, 257, 128, 46, 16, 1, true⟩, ⟨257, 258, 128, 46, 10, 1, true⟩]
private theorem b6r7b_01b_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r7b_01b_pPos b6r7b_01b_pNeg b6r7b_01b_pPosCol b6r7b_01b_pNegCol
      103575 103610 279983 279996 200000 1 48 1 258 128 256 128 b6r7b_01b_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r7b_01b_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_01b_od1_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r7b_01b_od1_g0 :
    OnRect 103575 103610 279983 279996 200000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r7b_01b_alpha 48 1 1
        256 128 258 128) :=
  b6r7b_01b_gOddSeg 1 256 128 (by decide) 258 128 (by decide)
    b6r7b_01b_od1_g0_boxes rfl b6r7b_01b_od1_g0_ok

private theorem b6r7b_01b_od2_g0_0 :
    b6r7b_01b_odBoxOk 2
      ⟨1040, 1043, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01b_od2_g0_1 :
    b6r7b_01b_odBoxOk 2
      ⟨1043, 1046, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01b_od2_g0_2 :
    b6r7b_01b_odBoxOk 2
      ⟨1046, 1049, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01b_od2_g0_3 :
    b6r7b_01b_odBoxOk 2
      ⟨1049, 1052, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r7b_01b_od2_g0_boxes : List OddFastBox :=
  [⟨1040, 1043, 256, 44, 14, 1, false⟩, ⟨1043, 1046, 256, 44, 14, 1, false⟩,
   ⟨1046, 1049, 256, 44, 14, 1, false⟩, ⟨1049, 1052, 256, 44, 14, 1, false⟩]
private theorem b6r7b_01b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r7b_01b_pPos b6r7b_01b_pNeg b6r7b_01b_pPosCol b6r7b_01b_pNegCol
      103575 103610 279983 279996 200000 2 48 1 1052 256 1040 256 b6r7b_01b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r7b_01b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_01b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_01b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_01b_od2_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r7b_01b_od2_g0 :
    OnRect 103575 103610 279983 279996 200000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r7b_01b_alpha 48 1 2
        1040 256 1052 256) :=
  b6r7b_01b_gOddSeg 2 1040 256 (by decide) 1052 256 (by decide)
    b6r7b_01b_od2_g0_boxes rfl b6r7b_01b_od2_g0_ok

private theorem b6r7b_01b_od3_g0_0 :
    b6r7b_01b_odBoxOk 3
      ⟨4717, 4725, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01b_od3_g0_1 :
    b6r7b_01b_odBoxOk 3
      ⟨4725, 4733, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01b_od3_g0_2 :
    b6r7b_01b_odBoxOk 3
      ⟨4733, 4741, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01b_od3_g0_3 :
    b6r7b_01b_odBoxOk 3
      ⟨4741, 4749, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r7b_01b_od3_g0_boxes : List OddFastBox :=
  [⟨4717, 4725, 1024, 44, 16, 1, false⟩, ⟨4725, 4733, 1024, 44, 16, 1, false⟩,
   ⟨4733, 4741, 1024, 44, 16, 1, false⟩, ⟨4741, 4749, 1024, 44, 15, 1, false⟩]
private theorem b6r7b_01b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r7b_01b_pPos b6r7b_01b_pNeg b6r7b_01b_pPosCol b6r7b_01b_pNegCol
      103575 103610 279983 279996 200000 3 48 1 4749 1024 4717 1024 b6r7b_01b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r7b_01b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_01b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_01b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_01b_od3_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r7b_01b_od3_g0 :
    OnRect 103575 103610 279983 279996 200000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r7b_01b_alpha 48 1 3
        4717 1024 4749 1024) :=
  b6r7b_01b_gOddSeg 3 4717 1024 (by decide) 4749 1024 (by decide)
    b6r7b_01b_od3_g0_boxes rfl b6r7b_01b_od3_g0_ok

private theorem b6r7b_01b_od4_g0_0 :
    b6r7b_01b_odBoxOk 4
      ⟨6291, 6299, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_01b_od4_g0_1 :
    b6r7b_01b_odBoxOk 4
      ⟨6299, 6307, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r7b_01b_od4_g0_boxes : List OddFastBox :=
  [⟨6291, 6299, 1024, 42, 13, 1, false⟩, ⟨6299, 6307, 1024, 42, 13, 1, false⟩]
private theorem b6r7b_01b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r7b_01b_pPos b6r7b_01b_pNeg b6r7b_01b_pPosCol b6r7b_01b_pNegCol
      103575 103610 279983 279996 200000 4 48 1 6307 1024 6291 1024 b6r7b_01b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r7b_01b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_01b_od4_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r7b_01b_od4_g0 :
    OnRect 103575 103610 279983 279996 200000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r7b_01b_alpha 48 1 4
        6291 1024 6307 1024) :=
  b6r7b_01b_gOddSeg 4 6291 1024 (by decide) 6307 1024 (by decide)
    b6r7b_01b_od4_g0_boxes rfl b6r7b_01b_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
