/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09abbCore

/-!
# Tile-level gap boxes for `b3b_09abb` (windows the parent `pcp037` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b3b_09abb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b3b_09abb_m11 b3b_09abb_m12 b3b_09abb_m22
      b3b_09abb_m11Col b3b_09abb_m12Col b3b_09abb_m22Col
      b3b_09abb_hsI b3b_09abb_hσI b3b_09abb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5177 5184 13155 13170 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3b_09abb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3b_09abb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b3b_09abb_m11 b3b_09abb_m12 b3b_09abb_m22
    b3b_09abb_m11Col b3b_09abb_m12Col b3b_09abb_m22Col
    (by decide) (by decide) (by decide) b3b_09abb_mat_ok
    b3b_09abb_m11Col_ok b3b_09abb_m12Col_ok b3b_09abb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b3b_09abb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b3b_09abb_pPos b3b_09abb_pNeg
      b3b_09abb_pPosCol b3b_09abb_pNegCol
      5177 5184 13155 13170 10000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5177 5184 13155 13170 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_09abb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b3b_09abb_δ0I.Mem s35_scale
      (((13155 + 13170 - (5177 + 5184) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b3b_09abb_hδI.Mem s35_scale
      (((13170 - 13155 + (5184 - 5177) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3b_09abb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3b_09abb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b3b_09abb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b3b_09abb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3b_09abb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b3b_09abb_psi_ok
    b3b_09abb_pPosCol_ok b3b_09abb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b3b_09abb_ev0_g0_0 :
    b3b_09abb_evBoxOk 0
      ⟨192, 193, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private def b3b_09abb_ev0_g0_boxes : List EvenFastBox :=
  [⟨192, 193, 64, 23, 6, 1⟩]
private theorem b3b_09abb_ev0_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b3b_09abb_m11 b3b_09abb_m12 b3b_09abb_m22
      b3b_09abb_m11Col b3b_09abb_m12Col b3b_09abb_m22Col
      b3b_09abb_hsI b3b_09abb_hσI b3b_09abb_heI
      0 48 1 193 64 192 64 b3b_09abb_ev0_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b3b_09abb_ev0_g0_0 <|
  checkEvenSegFast_nil (by decide)

private theorem b3b_09abb_ev0_g0 :
    OnRect 5177 5184 13155 13170 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3b_09abb_alpha 48 1 0
        192 64 193 64) :=
  b3b_09abb_gEvenSeg 0 192 64 (by decide) 193 64 (by decide)
    b3b_09abb_ev0_g0_boxes rfl b3b_09abb_ev0_g0_ok

private theorem b3b_09abb_ev2_g0_0 :
    b3b_09abb_evBoxOk 2
      ⟨192, 193, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private def b3b_09abb_ev2_g0_boxes : List EvenFastBox :=
  [⟨192, 193, 64, 23, 6, 1⟩]
private theorem b3b_09abb_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b3b_09abb_m11 b3b_09abb_m12 b3b_09abb_m22
      b3b_09abb_m11Col b3b_09abb_m12Col b3b_09abb_m22Col
      b3b_09abb_hsI b3b_09abb_hσI b3b_09abb_heI
      2 48 1 193 64 192 64 b3b_09abb_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b3b_09abb_ev2_g0_0 <|
  checkEvenSegFast_nil (by decide)

private theorem b3b_09abb_ev2_g0 :
    OnRect 5177 5184 13155 13170 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3b_09abb_alpha 48 1 2
        192 64 193 64) :=
  b3b_09abb_gEvenSeg 2 192 64 (by decide) 193 64 (by decide)
    b3b_09abb_ev2_g0_boxes rfl b3b_09abb_ev2_g0_ok

private theorem b3b_09abb_ev2_g1_0 :
    b3b_09abb_evBoxOk 2
      ⟨5371, 5387, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_09abb_ev2_g1_1 :
    b3b_09abb_evBoxOk 2
      ⟨5387, 5403, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_09abb_ev2_g1_2 :
    b3b_09abb_evBoxOk 2
      ⟨5403, 5419, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_09abb_ev2_g1_3 :
    b3b_09abb_evBoxOk 2
      ⟨5419, 5435, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_09abb_ev2_g1_4 :
    b3b_09abb_evBoxOk 2
      ⟨5435, 5451, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_09abb_ev2_g1_5 :
    b3b_09abb_evBoxOk 2
      ⟨5451, 5467, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_09abb_ev2_g1_6 :
    b3b_09abb_evBoxOk 2
      ⟨5467, 5483, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_09abb_ev2_g1_7 :
    b3b_09abb_evBoxOk 2
      ⟨5483, 5499, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private def b3b_09abb_ev2_g1_boxes : List EvenFastBox :=
  [⟨5371, 5387, 1024, 22, 6, 1⟩, ⟨5387, 5403, 1024, 22, 6, 1⟩, ⟨5403, 5419, 1024, 22, 6, 1⟩,
   ⟨5419, 5435, 1024, 22, 6, 1⟩, ⟨5435, 5451, 1024, 22, 6, 1⟩, ⟨5451, 5467, 1024, 22, 6, 1⟩,
   ⟨5467, 5483, 1024, 22, 6, 1⟩, ⟨5483, 5499, 1024, 22, 6, 1⟩]
private theorem b3b_09abb_ev2_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b3b_09abb_m11 b3b_09abb_m12 b3b_09abb_m22
      b3b_09abb_m11Col b3b_09abb_m12Col b3b_09abb_m22Col
      b3b_09abb_hsI b3b_09abb_hσI b3b_09abb_heI
      2 48 1 5499 1024 5371 1024 b3b_09abb_ev2_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b3b_09abb_ev2_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09abb_ev2_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09abb_ev2_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09abb_ev2_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09abb_ev2_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09abb_ev2_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09abb_ev2_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09abb_ev2_g1_7 <|
  checkEvenSegFast_nil (by decide)

private theorem b3b_09abb_ev2_g1 :
    OnRect 5177 5184 13155 13170 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3b_09abb_alpha 48 1 2
        5371 1024 5499 1024) :=
  b3b_09abb_gEvenSeg 2 5371 1024 (by decide) 5499 1024 (by decide)
    b3b_09abb_ev2_g1_boxes rfl b3b_09abb_ev2_g1_ok

private theorem b3b_09abb_ev6_g0_0 :
    b3b_09abb_evBoxOk 6
      ⟨896, 897, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_09abb_ev6_g0_1 :
    b3b_09abb_evBoxOk 6
      ⟨897, 898, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private def b3b_09abb_ev6_g0_boxes : List EvenFastBox :=
  [⟨896, 897, 128, 21, 7, 1⟩, ⟨897, 898, 128, 21, 5, 1⟩]
private theorem b3b_09abb_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b3b_09abb_m11 b3b_09abb_m12 b3b_09abb_m22
      b3b_09abb_m11Col b3b_09abb_m12Col b3b_09abb_m22Col
      b3b_09abb_hsI b3b_09abb_hσI b3b_09abb_heI
      6 48 1 898 128 896 128 b3b_09abb_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b3b_09abb_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09abb_ev6_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem b3b_09abb_ev6_g0 :
    OnRect 5177 5184 13155 13170 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3b_09abb_alpha 48 1 6
        896 128 898 128) :=
  b3b_09abb_gEvenSeg 6 896 128 (by decide) 898 128 (by decide)
    b3b_09abb_ev6_g0_boxes rfl b3b_09abb_ev6_g0_ok

private theorem b3b_09abb_od0_g0_0 :
    b3b_09abb_odBoxOk 0
      ⟨384, 387, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od0_g0_1 :
    b3b_09abb_odBoxOk 0
      ⟨387, 390, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private def b3b_09abb_od0_g0_boxes : List OddFastBox :=
  [⟨384, 387, 128, 45, 14, 1, false⟩, ⟨387, 390, 128, 45, 10, 1, false⟩]
private theorem b3b_09abb_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_09abb_pPos b3b_09abb_pNeg b3b_09abb_pPosCol b3b_09abb_pNegCol
      5177 5184 13155 13170 10000 0 48 1 390 128 384 128 b3b_09abb_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_09abb_od0_g0 :
    OnRect 5177 5184 13155 13170 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_09abb_alpha 48 1 0
        384 128 390 128) :=
  b3b_09abb_gOddSeg 0 384 128 (by decide) 390 128 (by decide)
    b3b_09abb_od0_g0_boxes rfl b3b_09abb_od0_g0_ok

private theorem b3b_09abb_od1_g0_0 :
    b3b_09abb_odBoxOk 1
      ⟨1024, 1033, 512, 46, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od1_g0_1 :
    b3b_09abb_odBoxOk 1
      ⟨1033, 1051, 512, 46, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od1_g0_2 :
    b3b_09abb_odBoxOk 1
      ⟨1051, 1069, 512, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od1_g0_3 :
    b3b_09abb_odBoxOk 1
      ⟨1069, 1096, 512, 46, 13, 4, true⟩ = true := by
  decide +kernel
private def b3b_09abb_od1_g0_boxes : List OddFastBox :=
  [⟨1024, 1033, 512, 46, 15, 4, true⟩, ⟨1033, 1051, 512, 46, 15, 4, true⟩,
   ⟨1051, 1069, 512, 46, 14, 1, true⟩, ⟨1069, 1096, 512, 46, 13, 4, true⟩]
private theorem b3b_09abb_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_09abb_pPos b3b_09abb_pNeg b3b_09abb_pPosCol b3b_09abb_pNegCol
      5177 5184 13155 13170 10000 1 48 1 1096 512 1024 512 b3b_09abb_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od1_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_09abb_od1_g0 :
    OnRect 5177 5184 13155 13170 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_09abb_alpha 48 1 1
        1024 512 1096 512) :=
  b3b_09abb_gOddSeg 1 1024 512 (by decide) 1096 512 (by decide)
    b3b_09abb_od1_g0_boxes rfl b3b_09abb_od1_g0_ok

private theorem b3b_09abb_od2_g0_0 :
    b3b_09abb_odBoxOk 2
      ⟨3351, 3383, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_1 :
    b3b_09abb_odBoxOk 2
      ⟨3383, 3415, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_2 :
    b3b_09abb_odBoxOk 2
      ⟨3415, 3447, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_3 :
    b3b_09abb_odBoxOk 2
      ⟨3447, 3479, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_4 :
    b3b_09abb_odBoxOk 2
      ⟨3479, 3495, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_5 :
    b3b_09abb_odBoxOk 2
      ⟨3495, 3511, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_6 :
    b3b_09abb_odBoxOk 2
      ⟨3511, 3527, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_7 :
    b3b_09abb_odBoxOk 2
      ⟨3527, 3543, 1024, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_8 :
    b3b_09abb_odBoxOk 2
      ⟨3543, 3551, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_9 :
    b3b_09abb_odBoxOk 2
      ⟨3551, 3559, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_10 :
    b3b_09abb_odBoxOk 2
      ⟨3559, 3567, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_11 :
    b3b_09abb_odBoxOk 2
      ⟨3567, 3575, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_12 :
    b3b_09abb_odBoxOk 2
      ⟨3575, 3583, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_13 :
    b3b_09abb_odBoxOk 2
      ⟨3583, 3599, 1024, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_14 :
    b3b_09abb_odBoxOk 2
      ⟨3599, 3607, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_15 :
    b3b_09abb_odBoxOk 2
      ⟨3607, 3615, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_16 :
    b3b_09abb_odBoxOk 2
      ⟨3615, 3623, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_17 :
    b3b_09abb_odBoxOk 2
      ⟨3623, 3631, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_18 :
    b3b_09abb_odBoxOk 2
      ⟨3631, 3647, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_19 :
    b3b_09abb_odBoxOk 2
      ⟨3647, 3663, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_20 :
    b3b_09abb_odBoxOk 2
      ⟨3663, 3679, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_21 :
    b3b_09abb_odBoxOk 2
      ⟨3679, 3695, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_22 :
    b3b_09abb_odBoxOk 2
      ⟨3695, 3711, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_23 :
    b3b_09abb_odBoxOk 2
      ⟨3711, 3727, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_24 :
    b3b_09abb_odBoxOk 2
      ⟨3727, 3743, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_25 :
    b3b_09abb_odBoxOk 2
      ⟨3743, 3759, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_26 :
    b3b_09abb_odBoxOk 2
      ⟨3759, 3791, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_27 :
    b3b_09abb_odBoxOk 2
      ⟨3791, 3823, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_28 :
    b3b_09abb_odBoxOk 2
      ⟨3823, 3855, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_29 :
    b3b_09abb_odBoxOk 2
      ⟨3855, 3887, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_30 :
    b3b_09abb_odBoxOk 2
      ⟨3887, 3919, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_31 :
    b3b_09abb_odBoxOk 2
      ⟨3919, 3951, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_32 :
    b3b_09abb_odBoxOk 2
      ⟨3951, 3983, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_33 :
    b3b_09abb_odBoxOk 2
      ⟨3983, 4015, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_34 :
    b3b_09abb_odBoxOk 2
      ⟨4015, 4047, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_35 :
    b3b_09abb_odBoxOk 2
      ⟨4047, 4079, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_36 :
    b3b_09abb_odBoxOk 2
      ⟨4079, 4111, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_37 :
    b3b_09abb_odBoxOk 2
      ⟨4111, 4143, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_38 :
    b3b_09abb_odBoxOk 2
      ⟨4143, 4175, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_39 :
    b3b_09abb_odBoxOk 2
      ⟨4175, 4207, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_40 :
    b3b_09abb_odBoxOk 2
      ⟨4207, 4239, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_41 :
    b3b_09abb_odBoxOk 2
      ⟨4239, 4271, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_42 :
    b3b_09abb_odBoxOk 2
      ⟨4271, 4303, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_43 :
    b3b_09abb_odBoxOk 2
      ⟨4303, 4335, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_44 :
    b3b_09abb_odBoxOk 2
      ⟨4335, 4367, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_45 :
    b3b_09abb_odBoxOk 2
      ⟨4367, 4399, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_46 :
    b3b_09abb_odBoxOk 2
      ⟨4399, 4431, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_47 :
    b3b_09abb_odBoxOk 2
      ⟨4431, 4463, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_48 :
    b3b_09abb_odBoxOk 2
      ⟨4463, 4495, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_49 :
    b3b_09abb_odBoxOk 2
      ⟨4495, 4527, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_50 :
    b3b_09abb_odBoxOk 2
      ⟨4527, 4559, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_51 :
    b3b_09abb_odBoxOk 2
      ⟨4559, 4591, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_52 :
    b3b_09abb_odBoxOk 2
      ⟨4591, 4623, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_53 :
    b3b_09abb_odBoxOk 2
      ⟨4623, 4655, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_54 :
    b3b_09abb_odBoxOk 2
      ⟨4655, 4671, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_55 :
    b3b_09abb_odBoxOk 2
      ⟨4671, 4687, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_56 :
    b3b_09abb_odBoxOk 2
      ⟨4687, 4703, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_57 :
    b3b_09abb_odBoxOk 2
      ⟨4703, 4719, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_58 :
    b3b_09abb_odBoxOk 2
      ⟨4719, 4735, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_59 :
    b3b_09abb_odBoxOk 2
      ⟨4735, 4751, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_60 :
    b3b_09abb_odBoxOk 2
      ⟨4751, 4767, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_61 :
    b3b_09abb_odBoxOk 2
      ⟨4767, 4783, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_62 :
    b3b_09abb_odBoxOk 2
      ⟨4783, 4799, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_63 :
    b3b_09abb_odBoxOk 2
      ⟨4799, 4815, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_64 :
    b3b_09abb_odBoxOk 2
      ⟨4815, 4831, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_65 :
    b3b_09abb_odBoxOk 2
      ⟨4831, 4847, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_66 :
    b3b_09abb_odBoxOk 2
      ⟨4847, 4863, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_67 :
    b3b_09abb_odBoxOk 2
      ⟨4863, 4879, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_68 :
    b3b_09abb_odBoxOk 2
      ⟨4879, 4895, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_69 :
    b3b_09abb_odBoxOk 2
      ⟨4895, 4911, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_70 :
    b3b_09abb_odBoxOk 2
      ⟨4911, 4943, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_71 :
    b3b_09abb_odBoxOk 2
      ⟨4943, 4975, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_72 :
    b3b_09abb_odBoxOk 2
      ⟨4975, 5007, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_73 :
    b3b_09abb_odBoxOk 2
      ⟨5007, 5039, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_74 :
    b3b_09abb_odBoxOk 2
      ⟨5039, 5071, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_75 :
    b3b_09abb_odBoxOk 2
      ⟨5071, 5103, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_g0_76 :
    b3b_09abb_odBoxOk 2
      ⟨5103, 5143, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def b3b_09abb_od2_g0_boxes : List OddFastBox :=
  [⟨3351, 3383, 1024, 45, 12, 1, true⟩, ⟨3383, 3415, 1024, 45, 12, 1, true⟩,
   ⟨3415, 3447, 1024, 45, 13, 1, true⟩, ⟨3447, 3479, 1024, 45, 14, 1, true⟩,
   ⟨3479, 3495, 1024, 45, 13, 1, true⟩, ⟨3495, 3511, 1024, 45, 14, 1, true⟩,
   ⟨3511, 3527, 1024, 45, 15, 1, true⟩, ⟨3527, 3543, 1024, 45, 15, 4, true⟩,
   ⟨3543, 3551, 1024, 45, 15, 1, true⟩, ⟨3551, 3559, 1024, 45, 15, 1, true⟩,
   ⟨3559, 3567, 1024, 45, 15, 1, true⟩, ⟨3567, 3575, 1024, 45, 15, 1, true⟩,
   ⟨3575, 3583, 1024, 45, 15, 1, true⟩, ⟨3583, 3599, 1024, 45, 17, 4, true⟩,
   ⟨3599, 3607, 1024, 45, 14, 1, false⟩, ⟨3607, 3615, 1024, 45, 14, 1, false⟩,
   ⟨3615, 3623, 1024, 45, 13, 1, false⟩, ⟨3623, 3631, 1024, 45, 13, 1, false⟩,
   ⟨3631, 3647, 1024, 45, 15, 1, false⟩, ⟨3647, 3663, 1024, 45, 13, 1, false⟩,
   ⟨3663, 3679, 1024, 45, 13, 1, false⟩, ⟨3679, 3695, 1024, 45, 13, 1, false⟩,
   ⟨3695, 3711, 1024, 45, 12, 1, false⟩, ⟨3711, 3727, 1024, 45, 12, 1, false⟩,
   ⟨3727, 3743, 1024, 45, 12, 1, false⟩, ⟨3743, 3759, 1024, 45, 12, 1, false⟩,
   ⟨3759, 3791, 1024, 45, 13, 1, false⟩, ⟨3791, 3823, 1024, 45, 13, 1, false⟩,
   ⟨3823, 3855, 1024, 45, 12, 1, false⟩, ⟨3855, 3887, 1024, 45, 12, 1, false⟩,
   ⟨3887, 3919, 1024, 45, 11, 1, false⟩, ⟨3919, 3951, 1024, 45, 11, 1, false⟩,
   ⟨3951, 3983, 1024, 45, 11, 1, false⟩, ⟨3983, 4015, 1024, 45, 11, 1, false⟩,
   ⟨4015, 4047, 1024, 45, 11, 1, false⟩, ⟨4047, 4079, 1024, 45, 11, 1, false⟩,
   ⟨4079, 4111, 1024, 45, 11, 1, false⟩, ⟨4111, 4143, 1024, 44, 11, 1, false⟩,
   ⟨4143, 4175, 1024, 44, 11, 1, false⟩, ⟨4175, 4207, 1024, 44, 11, 1, false⟩,
   ⟨4207, 4239, 1024, 44, 11, 1, false⟩, ⟨4239, 4271, 1024, 44, 11, 1, false⟩,
   ⟨4271, 4303, 1024, 44, 11, 1, false⟩, ⟨4303, 4335, 1024, 44, 11, 1, false⟩,
   ⟨4335, 4367, 1024, 44, 11, 1, false⟩, ⟨4367, 4399, 1024, 44, 11, 1, false⟩,
   ⟨4399, 4431, 1024, 44, 11, 1, false⟩, ⟨4431, 4463, 1024, 44, 11, 1, false⟩,
   ⟨4463, 4495, 1024, 44, 11, 1, false⟩, ⟨4495, 4527, 1024, 44, 12, 1, false⟩,
   ⟨4527, 4559, 1024, 44, 12, 1, false⟩, ⟨4559, 4591, 1024, 44, 12, 1, false⟩,
   ⟨4591, 4623, 1024, 44, 13, 1, false⟩, ⟨4623, 4655, 1024, 44, 14, 1, false⟩,
   ⟨4655, 4671, 1024, 44, 12, 1, false⟩, ⟨4671, 4687, 1024, 44, 12, 1, false⟩,
   ⟨4687, 4703, 1024, 44, 12, 1, false⟩, ⟨4703, 4719, 1024, 44, 13, 1, false⟩,
   ⟨4719, 4735, 1024, 44, 13, 1, false⟩, ⟨4735, 4751, 1024, 44, 13, 1, false⟩,
   ⟨4751, 4767, 1024, 44, 13, 1, false⟩, ⟨4767, 4783, 1024, 44, 13, 1, false⟩,
   ⟨4783, 4799, 1024, 44, 13, 1, false⟩, ⟨4799, 4815, 1024, 44, 13, 1, false⟩,
   ⟨4815, 4831, 1024, 44, 13, 1, false⟩, ⟨4831, 4847, 1024, 44, 13, 1, false⟩,
   ⟨4847, 4863, 1024, 44, 13, 1, false⟩, ⟨4863, 4879, 1024, 44, 12, 1, false⟩,
   ⟨4879, 4895, 1024, 44, 12, 1, false⟩, ⟨4895, 4911, 1024, 44, 12, 1, false⟩,
   ⟨4911, 4943, 1024, 44, 14, 1, false⟩, ⟨4943, 4975, 1024, 44, 12, 1, false⟩,
   ⟨4975, 5007, 1024, 44, 12, 1, false⟩, ⟨5007, 5039, 1024, 44, 11, 1, false⟩,
   ⟨5039, 5071, 1024, 44, 11, 1, false⟩, ⟨5071, 5103, 1024, 44, 11, 1, false⟩,
   ⟨5103, 5143, 1024, 44, 11, 1, false⟩]
private theorem b3b_09abb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_09abb_pPos b3b_09abb_pNeg b3b_09abb_pPosCol b3b_09abb_pNegCol
      5177 5184 13155 13170 10000 2 48 1 5143 1024 3351 1024 b3b_09abb_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od2_g0_76 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_09abb_od2_g0 :
    OnRect 5177 5184 13155 13170 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_09abb_alpha 48 1 2
        3351 1024 5143 1024) :=
  b3b_09abb_gOddSeg 2 3351 1024 (by decide) 5143 1024 (by decide)
    b3b_09abb_od2_g0_boxes rfl b3b_09abb_od2_g0_ok

private theorem b3b_09abb_od3_g0_0 :
    b3b_09abb_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_1 :
    b3b_09abb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_2 :
    b3b_09abb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_3 :
    b3b_09abb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_4 :
    b3b_09abb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_5 :
    b3b_09abb_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_6 :
    b3b_09abb_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_7 :
    b3b_09abb_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_8 :
    b3b_09abb_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_9 :
    b3b_09abb_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_10 :
    b3b_09abb_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_11 :
    b3b_09abb_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_12 :
    b3b_09abb_odBoxOk 3
      ⟨280, 281, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_13 :
    b3b_09abb_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_14 :
    b3b_09abb_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_15 :
    b3b_09abb_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_16 :
    b3b_09abb_odBoxOk 3
      ⟨284, 285, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_17 :
    b3b_09abb_odBoxOk 3
      ⟨285, 286, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_18 :
    b3b_09abb_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_19 :
    b3b_09abb_odBoxOk 3
      ⟨287, 288, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_20 :
    b3b_09abb_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_21 :
    b3b_09abb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_22 :
    b3b_09abb_odBoxOk 3
      ⟨578, 579, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_23 :
    b3b_09abb_odBoxOk 3
      ⟨579, 580, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_24 :
    b3b_09abb_odBoxOk 3
      ⟨580, 581, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_25 :
    b3b_09abb_odBoxOk 3
      ⟨581, 582, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_26 :
    b3b_09abb_odBoxOk 3
      ⟨582, 583, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_27 :
    b3b_09abb_odBoxOk 3
      ⟨583, 584, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_28 :
    b3b_09abb_odBoxOk 3
      ⟨584, 585, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_29 :
    b3b_09abb_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_30 :
    b3b_09abb_odBoxOk 3
      ⟨586, 587, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_31 :
    b3b_09abb_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_32 :
    b3b_09abb_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_33 :
    b3b_09abb_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_34 :
    b3b_09abb_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_35 :
    b3b_09abb_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_36 :
    b3b_09abb_odBoxOk 3
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_37 :
    b3b_09abb_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_38 :
    b3b_09abb_odBoxOk 3
      ⟨594, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_39 :
    b3b_09abb_odBoxOk 3
      ⟨595, 597, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_40 :
    b3b_09abb_odBoxOk 3
      ⟨597, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_41 :
    b3b_09abb_odBoxOk 3
      ⟨599, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_42 :
    b3b_09abb_odBoxOk 3
      ⟨601, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_43 :
    b3b_09abb_odBoxOk 3
      ⟨603, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_44 :
    b3b_09abb_odBoxOk 3
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_45 :
    b3b_09abb_odBoxOk 3
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_46 :
    b3b_09abb_odBoxOk 3
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_47 :
    b3b_09abb_odBoxOk 3
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_48 :
    b3b_09abb_odBoxOk 3
      ⟨613, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_49 :
    b3b_09abb_odBoxOk 3
      ⟨615, 619, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_50 :
    b3b_09abb_odBoxOk 3
      ⟨619, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_51 :
    b3b_09abb_odBoxOk 3
      ⟨623, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_52 :
    b3b_09abb_odBoxOk 3
      ⟨627, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_53 :
    b3b_09abb_odBoxOk 3
      ⟨631, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_54 :
    b3b_09abb_odBoxOk 3
      ⟨635, 639, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_55 :
    b3b_09abb_odBoxOk 3
      ⟨639, 643, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_56 :
    b3b_09abb_odBoxOk 3
      ⟨643, 647, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_57 :
    b3b_09abb_odBoxOk 3
      ⟨647, 651, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_58 :
    b3b_09abb_odBoxOk 3
      ⟨651, 655, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_59 :
    b3b_09abb_odBoxOk 3
      ⟨1310, 1317, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od3_g0_60 :
    b3b_09abb_odBoxOk 3
      ⟨1317, 1324, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def b3b_09abb_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 12, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 12, 1, true⟩,
   ⟨134, 135, 32, 44, 12, 1, true⟩, ⟨135, 136, 32, 44, 12, 1, true⟩,
   ⟨136, 137, 32, 44, 12, 1, true⟩, ⟨137, 138, 32, 44, 13, 1, true⟩,
   ⟨138, 139, 32, 44, 14, 1, true⟩, ⟨139, 140, 32, 44, 14, 1, true⟩,
   ⟨280, 281, 64, 44, 12, 1, true⟩, ⟨281, 282, 64, 44, 13, 1, true⟩,
   ⟨282, 283, 64, 44, 13, 1, true⟩, ⟨283, 284, 64, 44, 13, 1, true⟩,
   ⟨284, 285, 64, 44, 14, 1, true⟩, ⟨285, 286, 64, 44, 14, 1, true⟩,
   ⟨286, 287, 64, 44, 14, 1, true⟩, ⟨287, 288, 64, 44, 15, 1, true⟩,
   ⟨576, 577, 128, 44, 14, 1, false⟩, ⟨577, 578, 128, 44, 14, 1, false⟩,
   ⟨578, 579, 128, 44, 15, 1, false⟩, ⟨579, 580, 128, 44, 15, 1, false⟩,
   ⟨580, 581, 128, 44, 16, 1, false⟩, ⟨581, 582, 128, 44, 16, 1, false⟩,
   ⟨582, 583, 128, 44, 16, 1, false⟩, ⟨583, 584, 128, 44, 16, 1, false⟩,
   ⟨584, 585, 128, 44, 16, 1, false⟩, ⟨585, 586, 128, 44, 15, 1, false⟩,
   ⟨586, 587, 128, 44, 15, 1, false⟩, ⟨587, 588, 128, 44, 14, 1, false⟩,
   ⟨588, 589, 128, 44, 14, 1, false⟩, ⟨589, 590, 128, 44, 14, 1, false⟩,
   ⟨590, 591, 128, 44, 14, 1, false⟩, ⟨591, 592, 128, 44, 14, 1, false⟩,
   ⟨592, 593, 128, 44, 14, 1, false⟩, ⟨593, 594, 128, 44, 13, 1, false⟩,
   ⟨594, 595, 128, 44, 13, 1, false⟩, ⟨595, 597, 128, 44, 15, 1, false⟩,
   ⟨597, 599, 128, 44, 14, 1, false⟩, ⟨599, 601, 128, 44, 13, 1, false⟩,
   ⟨601, 603, 128, 44, 13, 1, false⟩, ⟨603, 605, 128, 44, 13, 1, false⟩,
   ⟨605, 607, 128, 44, 12, 1, false⟩, ⟨607, 609, 128, 44, 12, 1, false⟩,
   ⟨609, 611, 128, 44, 12, 1, false⟩, ⟨611, 613, 128, 44, 12, 1, false⟩,
   ⟨613, 615, 128, 44, 12, 1, false⟩, ⟨615, 619, 128, 44, 14, 1, false⟩,
   ⟨619, 623, 128, 44, 13, 1, false⟩, ⟨623, 627, 128, 44, 12, 1, false⟩,
   ⟨627, 631, 128, 44, 12, 1, false⟩, ⟨631, 635, 128, 44, 12, 1, false⟩,
   ⟨635, 639, 128, 44, 11, 1, false⟩, ⟨639, 643, 128, 44, 11, 1, false⟩,
   ⟨643, 647, 128, 43, 11, 1, false⟩, ⟨647, 651, 128, 43, 11, 1, false⟩,
   ⟨651, 655, 128, 43, 11, 1, false⟩, ⟨1310, 1317, 256, 43, 10, 1, false⟩,
   ⟨1317, 1324, 256, 43, 10, 1, false⟩]
private theorem b3b_09abb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_09abb_pPos b3b_09abb_pNeg b3b_09abb_pPosCol b3b_09abb_pNegCol
      5177 5184 13155 13170 10000 3 48 1 1324 256 128 32 b3b_09abb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od3_g0_60 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_09abb_od3_g0 :
    OnRect 5177 5184 13155 13170 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_09abb_alpha 48 1 3
        128 32 1324 256) :=
  b3b_09abb_gOddSeg 3 128 32 (by decide) 1324 256 (by decide)
    b3b_09abb_od3_g0_boxes rfl b3b_09abb_od3_g0_ok

private theorem b3b_09abb_od4_g0_0 :
    b3b_09abb_odBoxOk 4
      ⟨3017, 3036, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od4_g0_1 :
    b3b_09abb_odBoxOk 4
      ⟨6072, 6091, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od4_g0_2 :
    b3b_09abb_odBoxOk 4
      ⟨6091, 6110, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od4_g0_3 :
    b3b_09abb_odBoxOk 4
      ⟨6110, 6129, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od4_g0_4 :
    b3b_09abb_odBoxOk 4
      ⟨6129, 6148, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od4_g0_5 :
    b3b_09abb_odBoxOk 4
      ⟨6148, 6167, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od4_g0_6 :
    b3b_09abb_odBoxOk 4
      ⟨6167, 6186, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od4_g0_7 :
    b3b_09abb_odBoxOk 4
      ⟨6186, 6205, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od4_g0_8 :
    b3b_09abb_odBoxOk 4
      ⟨6205, 6224, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od4_g0_9 :
    b3b_09abb_odBoxOk 4
      ⟨6224, 6243, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od4_g0_10 :
    b3b_09abb_odBoxOk 4
      ⟨6243, 6262, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od4_g0_11 :
    b3b_09abb_odBoxOk 4
      ⟨3131, 3150, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od4_g0_12 :
    b3b_09abb_odBoxOk 4
      ⟨3150, 3169, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def b3b_09abb_od4_g0_boxes : List OddFastBox :=
  [⟨3017, 3036, 512, 43, 12, 1, false⟩, ⟨6072, 6091, 1024, 43, 11, 1, false⟩,
   ⟨6091, 6110, 1024, 43, 11, 1, false⟩, ⟨6110, 6129, 1024, 43, 11, 1, false⟩,
   ⟨6129, 6148, 1024, 43, 12, 1, false⟩, ⟨6148, 6167, 1024, 42, 12, 1, false⟩,
   ⟨6167, 6186, 1024, 42, 12, 1, false⟩, ⟨6186, 6205, 1024, 42, 12, 1, false⟩,
   ⟨6205, 6224, 1024, 42, 12, 1, false⟩, ⟨6224, 6243, 1024, 42, 11, 1, false⟩,
   ⟨6243, 6262, 1024, 42, 11, 1, false⟩, ⟨3131, 3150, 512, 42, 13, 1, false⟩,
   ⟨3150, 3169, 512, 42, 11, 1, false⟩]
private theorem b3b_09abb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_09abb_pPos b3b_09abb_pNeg b3b_09abb_pPosCol b3b_09abb_pNegCol
      5177 5184 13155 13170 10000 4 48 1 3169 512 3017 512 b3b_09abb_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od4_g0_12 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_09abb_od4_g0 :
    OnRect 5177 5184 13155 13170 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_09abb_alpha 48 1 4
        3017 512 3169 512) :=
  b3b_09abb_gOddSeg 4 3017 512 (by decide) 3169 512 (by decide)
    b3b_09abb_od4_g0_boxes rfl b3b_09abb_od4_g0_ok

private theorem b3b_09abb_od6_g0_0 :
    b3b_09abb_odBoxOk 6
      ⟨3753, 3767, 512, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od6_g0_1 :
    b3b_09abb_odBoxOk 6
      ⟨3767, 3781, 512, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od6_g0_2 :
    b3b_09abb_odBoxOk 6
      ⟨3781, 3795, 512, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od6_g0_3 :
    b3b_09abb_odBoxOk 6
      ⟨3795, 3809, 512, 41, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od6_g0_4 :
    b3b_09abb_odBoxOk 6
      ⟨3809, 3823, 512, 41, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od6_g0_5 :
    b3b_09abb_odBoxOk 6
      ⟨3823, 3837, 512, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od6_g0_6 :
    b3b_09abb_odBoxOk 6
      ⟨3837, 3851, 512, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od6_g0_7 :
    b3b_09abb_odBoxOk 6
      ⟨3851, 3865, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def b3b_09abb_od6_g0_boxes : List OddFastBox :=
  [⟨3753, 3767, 512, 41, 12, 1, true⟩, ⟨3767, 3781, 512, 41, 13, 1, true⟩,
   ⟨3781, 3795, 512, 41, 13, 1, true⟩, ⟨3795, 3809, 512, 41, 14, 1, true⟩,
   ⟨3809, 3823, 512, 41, 14, 1, true⟩, ⟨3823, 3837, 512, 41, 13, 1, true⟩,
   ⟨3837, 3851, 512, 41, 12, 1, true⟩, ⟨3851, 3865, 512, 41, 12, 1, false⟩]
private theorem b3b_09abb_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_09abb_pPos b3b_09abb_pNeg b3b_09abb_pPosCol b3b_09abb_pNegCol
      5177 5184 13155 13170 10000 6 48 1 3865 512 3753 512 b3b_09abb_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09abb_od6_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_09abb_od6_g0 :
    OnRect 5177 5184 13155 13170 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_09abb_alpha 48 1 6
        3753 512 3865 512) :=
  b3b_09abb_gOddSeg 6 3753 512 (by decide) 3865 512 (by decide)
    b3b_09abb_od6_g0_boxes rfl b3b_09abb_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
