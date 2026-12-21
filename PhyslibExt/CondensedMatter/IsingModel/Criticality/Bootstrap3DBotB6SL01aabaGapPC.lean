/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabaCore

/-!
# Tile-level gap boxes for `b6sl_01aaba` (windows the parent `pcp032` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6sl_01aaba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6sl_01aaba_m11 b6sl_01aaba_m12 b6sl_01aaba_m22
      b6sl_01aaba_m11Col b6sl_01aaba_m12Col b6sl_01aaba_m22Col
      b6sl_01aaba_hsI b6sl_01aaba_hσI b6sl_01aaba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 82832 82839 223500 223520 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6sl_01aaba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6sl_01aaba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6sl_01aaba_m11 b6sl_01aaba_m12 b6sl_01aaba_m22
    b6sl_01aaba_m11Col b6sl_01aaba_m12Col b6sl_01aaba_m22Col
    (by decide) (by decide) (by decide) b6sl_01aaba_mat_ok
    b6sl_01aaba_m11Col_ok b6sl_01aaba_m12Col_ok b6sl_01aaba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6sl_01aaba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6sl_01aaba_pPos b6sl_01aaba_pNeg
      b6sl_01aaba_pPosCol b6sl_01aaba_pNegCol
      82832 82839 223500 223520 160000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 82832 82839 223500 223520 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sl_01aaba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6sl_01aaba_δ0I.Mem s35_scale
      (((223500 + 223520 - (82832 + 82839) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6sl_01aaba_hδI.Mem s35_scale
      (((223520 - 223500 + (82839 - 82832) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6sl_01aaba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6sl_01aaba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6sl_01aaba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6sl_01aaba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6sl_01aaba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6sl_01aaba_psi_ok
    b6sl_01aaba_pPosCol_ok b6sl_01aaba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6sl_01aaba_od0_g0_0 :
    b6sl_01aaba_odBoxOk 0
      ⟨192, 193, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private def b6sl_01aaba_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 14, 1, false⟩]
private theorem b6sl_01aaba_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sl_01aaba_pPos b6sl_01aaba_pNeg b6sl_01aaba_pPosCol b6sl_01aaba_pNegCol
      82832 82839 223500 223520 160000 0 48 1 193 64 192 64 b6sl_01aaba_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6sl_01aaba_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b6sl_01aaba_od0_g0 :
    OnRect 82832 82839 223500 223520 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sl_01aaba_alpha 48 1 0
        192 64 193 64) :=
  b6sl_01aaba_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    b6sl_01aaba_od0_g0_boxes rfl b6sl_01aaba_od0_g0_ok

private theorem b6sl_01aaba_od1_g0_0 :
    b6sl_01aaba_odBoxOk 1
      ⟨256, 257, 128, 46, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od1_g0_1 :
    b6sl_01aaba_odBoxOk 1
      ⟨257, 258, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private def b6sl_01aaba_od1_g0_boxes : List OddFastBox :=
  [⟨256, 257, 128, 46, 15, 1, true⟩, ⟨257, 258, 128, 46, 10, 1, true⟩]
private theorem b6sl_01aaba_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sl_01aaba_pPos b6sl_01aaba_pNeg b6sl_01aaba_pPosCol b6sl_01aaba_pNegCol
      82832 82839 223500 223520 160000 1 48 1 258 128 256 128 b6sl_01aaba_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6sl_01aaba_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_01aaba_od1_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6sl_01aaba_od1_g0 :
    OnRect 82832 82839 223500 223520 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sl_01aaba_alpha 48 1 1
        256 128 258 128) :=
  b6sl_01aaba_gOddSeg 1 256 128 (by decide) 258 128 (by decide)
    b6sl_01aaba_od1_g0_boxes rfl b6sl_01aaba_od1_g0_ok

private theorem b6sl_01aaba_od2_g0_0 :
    b6sl_01aaba_odBoxOk 2
      ⟨1020, 1023, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od2_g0_1 :
    b6sl_01aaba_odBoxOk 2
      ⟨1023, 1026, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od2_g0_2 :
    b6sl_01aaba_odBoxOk 2
      ⟨1026, 1029, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od2_g0_3 :
    b6sl_01aaba_odBoxOk 2
      ⟨1029, 1032, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def b6sl_01aaba_od2_g0_boxes : List OddFastBox :=
  [⟨1020, 1023, 256, 45, 13, 1, false⟩, ⟨1023, 1026, 256, 45, 13, 1, false⟩,
   ⟨1026, 1029, 256, 44, 13, 1, false⟩, ⟨1029, 1032, 256, 44, 13, 1, false⟩]
private theorem b6sl_01aaba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sl_01aaba_pPos b6sl_01aaba_pNeg b6sl_01aaba_pPosCol b6sl_01aaba_pNegCol
      82832 82839 223500 223520 160000 2 48 1 1032 256 1020 256 b6sl_01aaba_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6sl_01aaba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_01aaba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_01aaba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_01aaba_od2_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6sl_01aaba_od2_g0 :
    OnRect 82832 82839 223500 223520 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sl_01aaba_alpha 48 1 2
        1020 256 1032 256) :=
  b6sl_01aaba_gOddSeg 2 1020 256 (by decide) 1032 256 (by decide)
    b6sl_01aaba_od2_g0_boxes rfl b6sl_01aaba_od2_g0_ok

private theorem b6sl_01aaba_od4_g0_0 :
    b6sl_01aaba_odBoxOk 4
      ⟨6283, 6291, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_g0_1 :
    b6sl_01aaba_odBoxOk 4
      ⟨6291, 6299, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def b6sl_01aaba_od4_g0_boxes : List OddFastBox :=
  [⟨6283, 6291, 1024, 42, 12, 1, false⟩, ⟨6291, 6299, 1024, 42, 12, 1, false⟩]
private theorem b6sl_01aaba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sl_01aaba_pPos b6sl_01aaba_pNeg b6sl_01aaba_pPosCol b6sl_01aaba_pNegCol
      82832 82839 223500 223520 160000 4 48 1 6299 1024 6283 1024 b6sl_01aaba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6sl_01aaba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6sl_01aaba_od4_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6sl_01aaba_od4_g0 :
    OnRect 82832 82839 223500 223520 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sl_01aaba_alpha 48 1 4
        6283 1024 6299 1024) :=
  b6sl_01aaba_gOddSeg 4 6283 1024 (by decide) 6299 1024 (by decide)
    b6sl_01aaba_od4_g0_boxes rfl b6sl_01aaba_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
