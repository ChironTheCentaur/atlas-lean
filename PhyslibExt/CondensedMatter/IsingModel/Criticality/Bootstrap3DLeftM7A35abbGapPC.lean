/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A35abbCore

/-!
# Tile-level gap boxes for `m7a_35abb` (windows the parent `pcp052` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_35abb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_35abb_m11 m7a_35abb_m12 m7a_35abb_m22
      m7a_35abb_m11Col m7a_35abb_m12Col m7a_35abb_m22Col
      m7a_35abb_hsI m7a_35abb_hσI m7a_35abb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 5145 5150 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_35abb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_35abb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_35abb_m11 m7a_35abb_m12 m7a_35abb_m22
    m7a_35abb_m11Col m7a_35abb_m12Col m7a_35abb_m22Col
    (by decide) (by decide) (by decide) m7a_35abb_mat_ok
    m7a_35abb_m11Col_ok m7a_35abb_m12Col_ok m7a_35abb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_35abb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_35abb_pPos m7a_35abb_pNeg
      m7a_35abb_pPosCol m7a_35abb_pNegCol
      2057 2060 5145 5150 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 5145 5150 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_35abb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_35abb_δ0I.Mem s35_scale
      (((5145 + 5150 - (2057 + 2060) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_35abb_hδI.Mem s35_scale
      (((5150 - 5145 + (2060 - 2057) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_35abb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_35abb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_35abb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_35abb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_35abb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_35abb_psi_ok
    m7a_35abb_pPosCol_ok m7a_35abb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_35abb_ev0_g0_0 :
    m7a_35abb_evBoxOk 0
      ⟨192, 193, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private def m7a_35abb_ev0_g0_boxes : List EvenFastBox :=
  [⟨192, 193, 64, 23, 7, 1⟩]
private theorem m7a_35abb_ev0_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7a_35abb_m11 m7a_35abb_m12 m7a_35abb_m22
      m7a_35abb_m11Col m7a_35abb_m12Col m7a_35abb_m22Col
      m7a_35abb_hsI m7a_35abb_hσI m7a_35abb_heI
      0 48 1 193 64 192 64 m7a_35abb_ev0_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7a_35abb_ev0_g0_0 <|
  checkEvenSegFast_nil (by decide)

private theorem m7a_35abb_ev0_g0 :
    OnRect 2057 2060 5145 5150 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_35abb_alpha 48 1 0
        192 64 193 64) :=
  m7a_35abb_gEvenSeg 0 192 64 (by decide) 193 64 (by decide)
    m7a_35abb_ev0_g0_boxes rfl m7a_35abb_ev0_g0_ok

private theorem m7a_35abb_ev6_g0_0 :
    m7a_35abb_evBoxOk 6
      ⟨896, 897, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7a_35abb_ev6_g0_1 :
    m7a_35abb_evBoxOk 6
      ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private def m7a_35abb_ev6_g0_boxes : List EvenFastBox :=
  [⟨896, 897, 128, 21, 7, 1⟩, ⟨897, 898, 128, 21, 6, 1⟩]
private theorem m7a_35abb_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7a_35abb_m11 m7a_35abb_m12 m7a_35abb_m22
      m7a_35abb_m11Col m7a_35abb_m12Col m7a_35abb_m22Col
      m7a_35abb_hsI m7a_35abb_hσI m7a_35abb_heI
      6 48 1 898 128 896 128 m7a_35abb_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7a_35abb_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7a_35abb_ev6_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m7a_35abb_ev6_g0 :
    OnRect 2057 2060 5145 5150 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_35abb_alpha 48 1 6
        896 128 898 128) :=
  m7a_35abb_gEvenSeg 6 896 128 (by decide) 898 128 (by decide)
    m7a_35abb_ev6_g0_boxes rfl m7a_35abb_ev6_g0_ok

private theorem m7a_35abb_od0_g0_0 :
    m7a_35abb_odBoxOk 0
      ⟨192, 193, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private def m7a_35abb_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 13, 1, false⟩]
private theorem m7a_35abb_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_35abb_pPos m7a_35abb_pNeg m7a_35abb_pPosCol m7a_35abb_pNegCol
      2057 2060 5145 5150 4000 0 48 1 193 64 192 64 m7a_35abb_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_35abb_od0_g0 :
    OnRect 2057 2060 5145 5150 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_35abb_alpha 48 1 0
        192 64 193 64) :=
  m7a_35abb_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    m7a_35abb_od0_g0_boxes rfl m7a_35abb_od0_g0_ok

private theorem m7a_35abb_od1_g0_0 :
    m7a_35abb_odBoxOk 1
      ⟨128, 129, 64, 46, 15, 4, true⟩ = true := by
  decide +kernel
private def m7a_35abb_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 15, 4, true⟩]
private theorem m7a_35abb_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_35abb_pPos m7a_35abb_pNeg m7a_35abb_pPosCol m7a_35abb_pNegCol
      2057 2060 5145 5150 4000 1 48 1 129 64 128 64 m7a_35abb_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_35abb_od1_g0 :
    OnRect 2057 2060 5145 5150 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_35abb_alpha 48 1 1
        128 64 129 64) :=
  m7a_35abb_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    m7a_35abb_od1_g0_boxes rfl m7a_35abb_od1_g0_ok

private theorem m7a_35abb_od2_g0_0 :
    m7a_35abb_odBoxOk 2
      ⟨3438, 3455, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_1 :
    m7a_35abb_odBoxOk 2
      ⟨3455, 3472, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_2 :
    m7a_35abb_odBoxOk 2
      ⟨3472, 3489, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_3 :
    m7a_35abb_odBoxOk 2
      ⟨3489, 3506, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_4 :
    m7a_35abb_odBoxOk 2
      ⟨3506, 3523, 1024, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_5 :
    m7a_35abb_odBoxOk 2
      ⟨7046, 7063, 2048, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_6 :
    m7a_35abb_odBoxOk 2
      ⟨7063, 7080, 2048, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_7 :
    m7a_35abb_odBoxOk 2
      ⟨7080, 7097, 2048, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_8 :
    m7a_35abb_odBoxOk 2
      ⟨7097, 7114, 2048, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_9 :
    m7a_35abb_odBoxOk 2
      ⟨7114, 7131, 2048, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_10 :
    m7a_35abb_odBoxOk 2
      ⟨7131, 7148, 2048, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_11 :
    m7a_35abb_odBoxOk 2
      ⟨3574, 3591, 1024, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_12 :
    m7a_35abb_odBoxOk 2
      ⟨7182, 7199, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_13 :
    m7a_35abb_odBoxOk 2
      ⟨7199, 7216, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_14 :
    m7a_35abb_odBoxOk 2
      ⟨7216, 7233, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_15 :
    m7a_35abb_odBoxOk 2
      ⟨7233, 7250, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_16 :
    m7a_35abb_odBoxOk 2
      ⟨3625, 3642, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_17 :
    m7a_35abb_odBoxOk 2
      ⟨3642, 3659, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_18 :
    m7a_35abb_odBoxOk 2
      ⟨3659, 3676, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_19 :
    m7a_35abb_odBoxOk 2
      ⟨3676, 3693, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g0_20 :
    m7a_35abb_odBoxOk 2
      ⟨3693, 3710, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private def m7a_35abb_od2_g0_boxes : List OddFastBox :=
  [⟨3438, 3455, 1024, 45, 13, 1, true⟩, ⟨3455, 3472, 1024, 45, 13, 1, true⟩,
   ⟨3472, 3489, 1024, 45, 14, 1, true⟩, ⟨3489, 3506, 1024, 45, 15, 1, true⟩,
   ⟨3506, 3523, 1024, 45, 17, 4, true⟩, ⟨7046, 7063, 2048, 45, 16, 1, true⟩,
   ⟨7063, 7080, 2048, 45, 17, 1, true⟩, ⟨7080, 7097, 2048, 45, 17, 1, true⟩,
   ⟨7097, 7114, 2048, 45, 17, 1, true⟩, ⟨7114, 7131, 2048, 45, 16, 1, true⟩,
   ⟨7131, 7148, 2048, 45, 15, 1, true⟩, ⟨3574, 3591, 1024, 45, 15, 4, true⟩,
   ⟨7182, 7199, 2048, 45, 14, 1, false⟩, ⟨7199, 7216, 2048, 45, 14, 1, false⟩,
   ⟨7216, 7233, 2048, 45, 13, 1, false⟩, ⟨7233, 7250, 2048, 45, 13, 1, false⟩,
   ⟨3625, 3642, 1024, 45, 15, 1, false⟩, ⟨3642, 3659, 1024, 45, 14, 1, false⟩,
   ⟨3659, 3676, 1024, 45, 13, 1, false⟩, ⟨3676, 3693, 1024, 45, 13, 1, false⟩,
   ⟨3693, 3710, 1024, 45, 12, 1, false⟩]
private theorem m7a_35abb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_35abb_pPos m7a_35abb_pNeg m7a_35abb_pPosCol m7a_35abb_pNegCol
      2057 2060 5145 5150 4000 2 48 1 3710 1024 3438 1024 m7a_35abb_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g0_20 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_35abb_od2_g0 :
    OnRect 2057 2060 5145 5150 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_35abb_alpha 48 1 2
        3438 1024 3710 1024) :=
  m7a_35abb_gOddSeg 2 3438 1024 (by decide) 3710 1024 (by decide)
    m7a_35abb_od2_g0_boxes rfl m7a_35abb_od2_g0_ok

private theorem m7a_35abb_od2_g1_0 :
    m7a_35abb_odBoxOk 2
      ⟨4508, 4531, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_1 :
    m7a_35abb_odBoxOk 2
      ⟨4531, 4554, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_2 :
    m7a_35abb_odBoxOk 2
      ⟨4554, 4577, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_3 :
    m7a_35abb_odBoxOk 2
      ⟨4577, 4600, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_4 :
    m7a_35abb_odBoxOk 2
      ⟨4600, 4623, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_5 :
    m7a_35abb_odBoxOk 2
      ⟨4623, 4646, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_6 :
    m7a_35abb_odBoxOk 2
      ⟨9292, 9315, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_7 :
    m7a_35abb_odBoxOk 2
      ⟨9315, 9338, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_8 :
    m7a_35abb_odBoxOk 2
      ⟨9338, 9361, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_9 :
    m7a_35abb_odBoxOk 2
      ⟨9361, 9384, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_10 :
    m7a_35abb_odBoxOk 2
      ⟨9384, 9407, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_11 :
    m7a_35abb_odBoxOk 2
      ⟨9407, 9430, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_12 :
    m7a_35abb_odBoxOk 2
      ⟨9430, 9453, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_13 :
    m7a_35abb_odBoxOk 2
      ⟨9453, 9476, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_14 :
    m7a_35abb_odBoxOk 2
      ⟨9476, 9499, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_15 :
    m7a_35abb_odBoxOk 2
      ⟨9499, 9522, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_16 :
    m7a_35abb_odBoxOk 2
      ⟨4761, 4784, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_17 :
    m7a_35abb_odBoxOk 2
      ⟨4784, 4807, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_18 :
    m7a_35abb_odBoxOk 2
      ⟨4807, 4830, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_19 :
    m7a_35abb_odBoxOk 2
      ⟨4830, 4853, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od2_g1_20 :
    m7a_35abb_odBoxOk 2
      ⟨4853, 4876, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m7a_35abb_od2_g1_boxes : List OddFastBox :=
  [⟨4508, 4531, 1024, 44, 12, 1, false⟩, ⟨4531, 4554, 1024, 44, 12, 1, false⟩,
   ⟨4554, 4577, 1024, 44, 13, 1, false⟩, ⟨4577, 4600, 1024, 44, 13, 1, false⟩,
   ⟨4600, 4623, 1024, 44, 13, 1, false⟩, ⟨4623, 4646, 1024, 44, 15, 1, false⟩,
   ⟨9292, 9315, 2048, 44, 13, 1, false⟩, ⟨9315, 9338, 2048, 44, 13, 1, false⟩,
   ⟨9338, 9361, 2048, 44, 13, 1, false⟩, ⟨9361, 9384, 2048, 44, 13, 1, false⟩,
   ⟨9384, 9407, 2048, 44, 13, 1, false⟩, ⟨9407, 9430, 2048, 44, 13, 1, false⟩,
   ⟨9430, 9453, 2048, 44, 13, 1, false⟩, ⟨9453, 9476, 2048, 44, 13, 1, false⟩,
   ⟨9476, 9499, 2048, 44, 13, 1, false⟩, ⟨9499, 9522, 2048, 44, 13, 1, false⟩,
   ⟨4761, 4784, 1024, 44, 15, 1, false⟩, ⟨4784, 4807, 1024, 44, 13, 1, false⟩,
   ⟨4807, 4830, 1024, 44, 13, 1, false⟩, ⟨4830, 4853, 1024, 44, 12, 1, false⟩,
   ⟨4853, 4876, 1024, 44, 12, 1, false⟩]
private theorem m7a_35abb_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_35abb_pPos m7a_35abb_pNeg m7a_35abb_pPosCol m7a_35abb_pNegCol
      2057 2060 5145 5150 4000 2 48 1 4876 1024 4508 1024 m7a_35abb_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od2_g1_20 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_35abb_od2_g1 :
    OnRect 2057 2060 5145 5150 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_35abb_alpha 48 1 2
        4508 1024 4876 1024) :=
  m7a_35abb_gOddSeg 2 4508 1024 (by decide) 4876 1024 (by decide)
    m7a_35abb_od2_g1_boxes rfl m7a_35abb_od2_g1_ok

private theorem m7a_35abb_od3_g0_0 :
    m7a_35abb_odBoxOk 3
      ⟨4449, 4470, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_1 :
    m7a_35abb_odBoxOk 3
      ⟨4470, 4491, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_2 :
    m7a_35abb_odBoxOk 3
      ⟨4491, 4512, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_3 :
    m7a_35abb_odBoxOk 3
      ⟨4512, 4533, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_4 :
    m7a_35abb_odBoxOk 3
      ⟨4533, 4554, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_5 :
    m7a_35abb_odBoxOk 3
      ⟨4554, 4575, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_6 :
    m7a_35abb_odBoxOk 3
      ⟨4575, 4596, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_7 :
    m7a_35abb_odBoxOk 3
      ⟨4596, 4617, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_8 :
    m7a_35abb_odBoxOk 3
      ⟨9234, 9255, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_9 :
    m7a_35abb_odBoxOk 3
      ⟨9255, 9276, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_10 :
    m7a_35abb_odBoxOk 3
      ⟨9276, 9297, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_11 :
    m7a_35abb_odBoxOk 3
      ⟨9297, 9318, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_12 :
    m7a_35abb_odBoxOk 3
      ⟨9318, 9339, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_13 :
    m7a_35abb_odBoxOk 3
      ⟨9339, 9360, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_14 :
    m7a_35abb_odBoxOk 3
      ⟨9360, 9381, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_15 :
    m7a_35abb_odBoxOk 3
      ⟨9381, 9402, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_16 :
    m7a_35abb_odBoxOk 3
      ⟨9402, 9423, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_17 :
    m7a_35abb_odBoxOk 3
      ⟨9423, 9465, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_18 :
    m7a_35abb_odBoxOk 3
      ⟨9465, 9507, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_19 :
    m7a_35abb_odBoxOk 3
      ⟨19014, 19077, 4096, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od3_g0_20 :
    m7a_35abb_odBoxOk 3
      ⟨19077, 19140, 4096, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m7a_35abb_od3_g0_boxes : List OddFastBox :=
  [⟨4449, 4470, 1024, 44, 13, 1, true⟩, ⟨4470, 4491, 1024, 44, 13, 1, true⟩,
   ⟨4491, 4512, 1024, 44, 14, 1, true⟩, ⟨4512, 4533, 1024, 44, 14, 1, true⟩,
   ⟨4533, 4554, 1024, 44, 14, 1, true⟩, ⟨4554, 4575, 1024, 44, 14, 1, true⟩,
   ⟨4575, 4596, 1024, 44, 15, 1, true⟩, ⟨4596, 4617, 1024, 44, 15, 1, true⟩,
   ⟨9234, 9255, 2048, 44, 14, 1, false⟩, ⟨9255, 9276, 2048, 44, 14, 1, false⟩,
   ⟨9276, 9297, 2048, 44, 14, 1, false⟩, ⟨9297, 9318, 2048, 44, 14, 1, false⟩,
   ⟨9318, 9339, 2048, 44, 13, 1, false⟩, ⟨9339, 9360, 2048, 44, 13, 1, false⟩,
   ⟨9360, 9381, 2048, 44, 13, 1, false⟩, ⟨9381, 9402, 2048, 44, 13, 1, false⟩,
   ⟨9402, 9423, 2048, 44, 12, 1, false⟩, ⟨9423, 9465, 2048, 44, 15, 1, false⟩,
   ⟨9465, 9507, 2048, 44, 14, 1, false⟩, ⟨19014, 19077, 4096, 44, 12, 1, false⟩,
   ⟨19077, 19140, 4096, 44, 12, 1, false⟩]
private theorem m7a_35abb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_35abb_pPos m7a_35abb_pNeg m7a_35abb_pPosCol m7a_35abb_pNegCol
      2057 2060 5145 5150 4000 3 48 1 19140 4096 4449 1024 m7a_35abb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od3_g0_20 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_35abb_od3_g0 :
    OnRect 2057 2060 5145 5150 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_35abb_alpha 48 1 3
        4449 1024 19140 4096) :=
  m7a_35abb_gOddSeg 3 4449 1024 (by decide) 19140 4096 (by decide)
    m7a_35abb_od3_g0_boxes rfl m7a_35abb_od3_g0_ok

private theorem m7a_35abb_od4_g0_0 :
    m7a_35abb_odBoxOk 4
      ⟨379, 380, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_g0_1 :
    m7a_35abb_odBoxOk 4
      ⟨380, 381, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_g0_2 :
    m7a_35abb_odBoxOk 4
      ⟨381, 382, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_g0_3 :
    m7a_35abb_odBoxOk 4
      ⟨382, 383, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_g0_4 :
    m7a_35abb_odBoxOk 4
      ⟨383, 384, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_g0_5 :
    m7a_35abb_odBoxOk 4
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_g0_6 :
    m7a_35abb_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_g0_7 :
    m7a_35abb_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_35abb_od4_g0_boxes : List OddFastBox :=
  [⟨379, 380, 64, 43, 11, 1, false⟩, ⟨380, 381, 64, 43, 12, 1, false⟩,
   ⟨381, 382, 64, 43, 12, 1, false⟩, ⟨382, 383, 64, 43, 12, 1, false⟩,
   ⟨383, 384, 64, 43, 12, 1, false⟩, ⟨384, 385, 64, 42, 12, 1, false⟩,
   ⟨385, 386, 64, 42, 11, 1, false⟩, ⟨386, 387, 64, 42, 11, 1, false⟩]
private theorem m7a_35abb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_35abb_pPos m7a_35abb_pNeg m7a_35abb_pPosCol m7a_35abb_pNegCol
      2057 2060 5145 5150 4000 4 48 1 387 64 379 64 m7a_35abb_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_35abb_od4_g0 :
    OnRect 2057 2060 5145 5150 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_35abb_alpha 48 1 4
        379 64 387 64) :=
  m7a_35abb_gOddSeg 4 379 64 (by decide) 387 64 (by decide)
    m7a_35abb_od4_g0_boxes rfl m7a_35abb_od4_g0_ok

private theorem m7a_35abb_od6_g0_0 :
    m7a_35abb_odBoxOk 6
      ⟨7639, 7663, 1024, 41, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od6_g0_1 :
    m7a_35abb_odBoxOk 6
      ⟨7663, 7687, 1024, 41, 14, 1, true⟩ = true := by
  decide +kernel
private def m7a_35abb_od6_g0_boxes : List OddFastBox :=
  [⟨7639, 7663, 1024, 41, 14, 1, true⟩, ⟨7663, 7687, 1024, 41, 14, 1, true⟩]
private theorem m7a_35abb_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_35abb_pPos m7a_35abb_pNeg m7a_35abb_pPosCol m7a_35abb_pNegCol
      2057 2060 5145 5150 4000 6 48 1 7687 1024 7639 1024 m7a_35abb_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_35abb_od6_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_35abb_od6_g0 :
    OnRect 2057 2060 5145 5150 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_35abb_alpha 48 1 6
        7639 1024 7687 1024) :=
  m7a_35abb_gOddSeg 6 7639 1024 (by decide) 7687 1024 (by decide)
    m7a_35abb_od6_g0_boxes rfl m7a_35abb_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
