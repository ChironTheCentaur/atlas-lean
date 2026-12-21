/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbbCore

/-!
# Tile-level gap boxes for `b5art5_00bbb` (windows the parent `pcp022` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b5art5_00bbb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
      b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 124332 124416 331955 332040 240000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5art5_00bbb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b5art5_00bbb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
    b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
    (by decide) (by decide) (by decide) b5art5_00bbb_mat_ok
    b5art5_00bbb_m11Col_ok b5art5_00bbb_m12Col_ok b5art5_00bbb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b5art5_00bbb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b5art5_00bbb_pPos b5art5_00bbb_pNeg
      b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 124332 124416 331955 332040 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5art5_00bbb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b5art5_00bbb_δ0I.Mem s35_scale
      (((331955 + 332040 - (124332 + 124416) : ℤ) : ℝ) / ((2 * 240000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b5art5_00bbb_hδI.Mem s35_scale
      (((332040 - 331955 + (124416 - 124332) : ℤ) : ℝ) / ((2 * 240000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b5art5_00bbb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b5art5_00bbb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b5art5_00bbb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b5art5_00bbb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b5art5_00bbb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b5art5_00bbb_psi_ok
    b5art5_00bbb_pPosCol_ok b5art5_00bbb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b5art5_00bbb_ev0_g0_0 :
    b5art5_00bbb_evBoxOk 0
      ⟨768, 769, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev0_g0_1 :
    b5art5_00bbb_evBoxOk 0
      ⟨769, 771, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev0_g0_2 :
    b5art5_00bbb_evBoxOk 0
      ⟨771, 772, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private def b5art5_00bbb_ev0_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 8, 1⟩, ⟨769, 771, 256, 23, 7, 1⟩, ⟨771, 772, 256, 27, 7, 1⟩]
private theorem b5art5_00bbb_ev0_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
      b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      0 48 1 772 256 768 256 b5art5_00bbb_ev0_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev0_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev0_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev0_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b5art5_00bbb_ev0_g0 :
    OnRect 124332 124416 331955 332040 240000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5art5_00bbb_alpha 48 1 0
        768 256 772 256) :=
  b5art5_00bbb_gEvenSeg 0 768 256 (by decide) 772 256 (by decide)
    b5art5_00bbb_ev0_g0_boxes rfl b5art5_00bbb_ev0_g0_ok

private theorem b5art5_00bbb_ev2_g0_0 :
    b5art5_00bbb_evBoxOk 2
      ⟨3072, 3073, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g0_1 :
    b5art5_00bbb_evBoxOk 2
      ⟨3073, 3075, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g0_2 :
    b5art5_00bbb_evBoxOk 2
      ⟨3075, 3079, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g0_3 :
    b5art5_00bbb_evBoxOk 2
      ⟨3079, 3087, 1024, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g0_4 :
    b5art5_00bbb_evBoxOk 2
      ⟨3087, 3088, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private def b5art5_00bbb_ev2_g0_boxes : List EvenFastBox :=
  [⟨3072, 3073, 1024, 27, 9, 1⟩, ⟨3073, 3075, 1024, 27, 8, 1⟩, ⟨3075, 3079, 1024, 27, 8, 1⟩,
   ⟨3079, 3087, 1024, 23, 8, 1⟩, ⟨3087, 3088, 1024, 27, 7, 1⟩]
private theorem b5art5_00bbb_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
      b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      2 48 1 3088 1024 3072 1024 b5art5_00bbb_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g0_4 <|
  checkEvenSegFast_nil (by decide)

private theorem b5art5_00bbb_ev2_g0 :
    OnRect 124332 124416 331955 332040 240000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5art5_00bbb_alpha 48 1 2
        3072 1024 3088 1024) :=
  b5art5_00bbb_gEvenSeg 2 3072 1024 (by decide) 3088 1024 (by decide)
    b5art5_00bbb_ev2_g0_boxes rfl b5art5_00bbb_ev2_g0_ok

private theorem b5art5_00bbb_ev2_g1_0 :
    b5art5_00bbb_evBoxOk 2
      ⟨11084, 11101, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_1 :
    b5art5_00bbb_evBoxOk 2
      ⟨11101, 11118, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_2 :
    b5art5_00bbb_evBoxOk 2
      ⟨11118, 11135, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_3 :
    b5art5_00bbb_evBoxOk 2
      ⟨11135, 11152, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_4 :
    b5art5_00bbb_evBoxOk 2
      ⟨11152, 11169, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_5 :
    b5art5_00bbb_evBoxOk 2
      ⟨11169, 11186, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_6 :
    b5art5_00bbb_evBoxOk 2
      ⟨11186, 11203, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_7 :
    b5art5_00bbb_evBoxOk 2
      ⟨11203, 11220, 2048, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_8 :
    b5art5_00bbb_evBoxOk 2
      ⟨11220, 11237, 2048, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_9 :
    b5art5_00bbb_evBoxOk 2
      ⟨22474, 22491, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_10 :
    b5art5_00bbb_evBoxOk 2
      ⟨22491, 22508, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_11 :
    b5art5_00bbb_evBoxOk 2
      ⟨22508, 22525, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_12 :
    b5art5_00bbb_evBoxOk 2
      ⟨22525, 22542, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_13 :
    b5art5_00bbb_evBoxOk 2
      ⟨22542, 22559, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_14 :
    b5art5_00bbb_evBoxOk 2
      ⟨22559, 22576, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_15 :
    b5art5_00bbb_evBoxOk 2
      ⟨22576, 22593, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_16 :
    b5art5_00bbb_evBoxOk 2
      ⟨22593, 22610, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_17 :
    b5art5_00bbb_evBoxOk 2
      ⟨22610, 22627, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_18 :
    b5art5_00bbb_evBoxOk 2
      ⟨22627, 22644, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_19 :
    b5art5_00bbb_evBoxOk 2
      ⟨22644, 22661, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_20 :
    b5art5_00bbb_evBoxOk 2
      ⟨22661, 22678, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_21 :
    b5art5_00bbb_evBoxOk 2
      ⟨22678, 22695, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_22 :
    b5art5_00bbb_evBoxOk 2
      ⟨22695, 22712, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_23 :
    b5art5_00bbb_evBoxOk 2
      ⟨22712, 22729, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_24 :
    b5art5_00bbb_evBoxOk 2
      ⟨22729, 22746, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_25 :
    b5art5_00bbb_evBoxOk 2
      ⟨22746, 22763, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_26 :
    b5art5_00bbb_evBoxOk 2
      ⟨22763, 22780, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_27 :
    b5art5_00bbb_evBoxOk 2
      ⟨22780, 22797, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_28 :
    b5art5_00bbb_evBoxOk 2
      ⟨22797, 22814, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_29 :
    b5art5_00bbb_evBoxOk 2
      ⟨22814, 22831, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_30 :
    b5art5_00bbb_evBoxOk 2
      ⟨22831, 22848, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_31 :
    b5art5_00bbb_evBoxOk 2
      ⟨22848, 22865, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_32 :
    b5art5_00bbb_evBoxOk 2
      ⟨22865, 22882, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_33 :
    b5art5_00bbb_evBoxOk 2
      ⟨22882, 22899, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_34 :
    b5art5_00bbb_evBoxOk 2
      ⟨22899, 22916, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_35 :
    b5art5_00bbb_evBoxOk 2
      ⟨22916, 22933, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_36 :
    b5art5_00bbb_evBoxOk 2
      ⟨22933, 22950, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_37 :
    b5art5_00bbb_evBoxOk 2
      ⟨11475, 11492, 2048, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_38 :
    b5art5_00bbb_evBoxOk 2
      ⟨11492, 11509, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_39 :
    b5art5_00bbb_evBoxOk 2
      ⟨11509, 11526, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_40 :
    b5art5_00bbb_evBoxOk 2
      ⟨11526, 11543, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_41 :
    b5art5_00bbb_evBoxOk 2
      ⟨11543, 11560, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_42 :
    b5art5_00bbb_evBoxOk 2
      ⟨11560, 11577, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_43 :
    b5art5_00bbb_evBoxOk 2
      ⟨11577, 11594, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_44 :
    b5art5_00bbb_evBoxOk 2
      ⟨11594, 11611, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev2_g1_45 :
    b5art5_00bbb_evBoxOk 2
      ⟨11611, 11628, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private def b5art5_00bbb_ev2_g1_boxes : List EvenFastBox :=
  [⟨11084, 11101, 2048, 22, 7, 1⟩, ⟨11101, 11118, 2048, 22, 7, 1⟩, ⟨11118, 11135, 2048, 22, 7, 1⟩,
   ⟨11135, 11152, 2048, 22, 7, 1⟩, ⟨11152, 11169, 2048, 22, 7, 1⟩, ⟨11169, 11186, 2048, 22, 7, 1⟩,
   ⟨11186, 11203, 2048, 22, 7, 1⟩, ⟨11203, 11220, 2048, 22, 8, 1⟩, ⟨11220, 11237, 2048, 22, 8, 1⟩,
   ⟨22474, 22491, 4096, 26, 7, 1⟩, ⟨22491, 22508, 4096, 26, 7, 1⟩, ⟨22508, 22525, 4096, 26, 7, 1⟩,
   ⟨22525, 22542, 4096, 26, 7, 1⟩, ⟨22542, 22559, 4096, 26, 7, 1⟩, ⟨22559, 22576, 4096, 26, 7, 1⟩,
   ⟨22576, 22593, 4096, 26, 7, 1⟩, ⟨22593, 22610, 4096, 26, 7, 1⟩, ⟨22610, 22627, 4096, 26, 7, 1⟩,
   ⟨22627, 22644, 4096, 26, 7, 1⟩, ⟨22644, 22661, 4096, 26, 7, 1⟩, ⟨22661, 22678, 4096, 26, 7, 1⟩,
   ⟨22678, 22695, 4096, 26, 7, 1⟩, ⟨22695, 22712, 4096, 26, 7, 1⟩, ⟨22712, 22729, 4096, 26, 7, 1⟩,
   ⟨22729, 22746, 4096, 26, 7, 1⟩, ⟨22746, 22763, 4096, 26, 7, 1⟩, ⟨22763, 22780, 4096, 26, 7, 1⟩,
   ⟨22780, 22797, 4096, 26, 7, 1⟩, ⟨22797, 22814, 4096, 26, 7, 1⟩, ⟨22814, 22831, 4096, 26, 7, 1⟩,
   ⟨22831, 22848, 4096, 26, 7, 1⟩, ⟨22848, 22865, 4096, 26, 7, 1⟩, ⟨22865, 22882, 4096, 26, 7, 1⟩,
   ⟨22882, 22899, 4096, 26, 7, 1⟩, ⟨22899, 22916, 4096, 26, 7, 1⟩, ⟨22916, 22933, 4096, 26, 7, 1⟩,
   ⟨22933, 22950, 4096, 26, 7, 1⟩, ⟨11475, 11492, 2048, 22, 8, 1⟩, ⟨11492, 11509, 2048, 22, 7, 1⟩,
   ⟨11509, 11526, 2048, 22, 7, 1⟩, ⟨11526, 11543, 2048, 22, 7, 1⟩, ⟨11543, 11560, 2048, 22, 7, 1⟩,
   ⟨11560, 11577, 2048, 22, 7, 1⟩, ⟨11577, 11594, 2048, 22, 7, 1⟩, ⟨11594, 11611, 2048, 22, 7, 1⟩,
   ⟨11611, 11628, 2048, 22, 7, 1⟩]
private theorem b5art5_00bbb_ev2_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
      b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      2 48 1 11628 2048 11084 2048 b5art5_00bbb_ev2_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev2_g1_45 <|
  checkEvenSegFast_nil (by decide)

private theorem b5art5_00bbb_ev2_g1 :
    OnRect 124332 124416 331955 332040 240000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5art5_00bbb_alpha 48 1 2
        11084 2048 11628 2048) :=
  b5art5_00bbb_gEvenSeg 2 11084 2048 (by decide) 11628 2048 (by decide)
    b5art5_00bbb_ev2_g1_boxes rfl b5art5_00bbb_ev2_g1_ok

private theorem b5art5_00bbb_ev4_g0_0 :
    b5art5_00bbb_evBoxOk 4
      ⟨640, 641, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev4_g0_1 :
    b5art5_00bbb_evBoxOk 4
      ⟨641, 642, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private def b5art5_00bbb_ev4_g0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 7, 1⟩, ⟨641, 642, 128, 22, 5, 1⟩]
private theorem b5art5_00bbb_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
      b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      4 48 1 642 128 640 128 b5art5_00bbb_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev4_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem b5art5_00bbb_ev4_g0 :
    OnRect 124332 124416 331955 332040 240000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5art5_00bbb_alpha 48 1 4
        640 128 642 128) :=
  b5art5_00bbb_gEvenSeg 4 640 128 (by decide) 642 128 (by decide)
    b5art5_00bbb_ev4_g0_boxes rfl b5art5_00bbb_ev4_g0_ok

private theorem b5art5_00bbb_ev4_g1_0 :
    b5art5_00bbb_evBoxOk 4
      ⟨2717, 2721, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev4_g1_1 :
    b5art5_00bbb_evBoxOk 4
      ⟨2721, 2725, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev4_g1_2 :
    b5art5_00bbb_evBoxOk 4
      ⟨2725, 2729, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev4_g1_3 :
    b5art5_00bbb_evBoxOk 4
      ⟨2729, 2733, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev4_g1_4 :
    b5art5_00bbb_evBoxOk 4
      ⟨2733, 2737, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev4_g1_5 :
    b5art5_00bbb_evBoxOk 4
      ⟨2737, 2741, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev4_g1_6 :
    b5art5_00bbb_evBoxOk 4
      ⟨2741, 2745, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev4_g1_7 :
    b5art5_00bbb_evBoxOk 4
      ⟨2745, 2749, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private def b5art5_00bbb_ev4_g1_boxes : List EvenFastBox :=
  [⟨2717, 2721, 512, 22, 7, 1⟩, ⟨2721, 2725, 512, 22, 7, 1⟩, ⟨2725, 2729, 512, 22, 7, 1⟩,
   ⟨2729, 2733, 512, 22, 7, 1⟩, ⟨2733, 2737, 512, 22, 7, 1⟩, ⟨2737, 2741, 512, 22, 7, 1⟩,
   ⟨2741, 2745, 512, 22, 7, 1⟩, ⟨2745, 2749, 512, 22, 6, 1⟩]
private theorem b5art5_00bbb_ev4_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
      b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      4 48 1 2749 512 2717 512 b5art5_00bbb_ev4_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev4_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev4_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev4_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev4_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev4_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev4_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev4_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev4_g1_7 <|
  checkEvenSegFast_nil (by decide)

private theorem b5art5_00bbb_ev4_g1 :
    OnRect 124332 124416 331955 332040 240000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5art5_00bbb_alpha 48 1 4
        2717 512 2749 512) :=
  b5art5_00bbb_gEvenSeg 4 2717 512 (by decide) 2749 512 (by decide)
    b5art5_00bbb_ev4_g1_boxes rfl b5art5_00bbb_ev4_g1_ok

private theorem b5art5_00bbb_ev6_g0_0 :
    b5art5_00bbb_evBoxOk 6
      ⟨3584, 3585, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_g0_1 :
    b5art5_00bbb_evBoxOk 6
      ⟨3585, 3587, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_g0_2 :
    b5art5_00bbb_evBoxOk 6
      ⟨3587, 3591, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_g0_3 :
    b5art5_00bbb_evBoxOk 6
      ⟨3591, 3592, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private def b5art5_00bbb_ev6_g0_boxes : List EvenFastBox :=
  [⟨3584, 3585, 512, 25, 8, 1⟩, ⟨3585, 3587, 512, 25, 7, 1⟩, ⟨3587, 3591, 512, 21, 6, 1⟩,
   ⟨3591, 3592, 512, 25, 6, 1⟩]
private theorem b5art5_00bbb_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
      b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      6 48 1 3592 512 3584 512 b5art5_00bbb_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g0_3 <|
  checkEvenSegFast_nil (by decide)

private theorem b5art5_00bbb_ev6_g0 :
    OnRect 124332 124416 331955 332040 240000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5art5_00bbb_alpha 48 1 6
        3584 512 3592 512) :=
  b5art5_00bbb_gEvenSeg 6 3584 512 (by decide) 3592 512 (by decide)
    b5art5_00bbb_ev6_g0_boxes rfl b5art5_00bbb_ev6_g0_ok

private theorem b5art5_00bbb_ev6_g1_0 :
    b5art5_00bbb_evBoxOk 6
      ⟨4984, 4987, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_g1_1 :
    b5art5_00bbb_evBoxOk 6
      ⟨4987, 4990, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_g1_2 :
    b5art5_00bbb_evBoxOk 6
      ⟨4990, 4993, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_g1_3 :
    b5art5_00bbb_evBoxOk 6
      ⟨4993, 4996, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_g1_4 :
    b5art5_00bbb_evBoxOk 6
      ⟨4996, 4999, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_g1_5 :
    b5art5_00bbb_evBoxOk 6
      ⟨4999, 5002, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_g1_6 :
    b5art5_00bbb_evBoxOk 6
      ⟨5002, 5005, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_g1_7 :
    b5art5_00bbb_evBoxOk 6
      ⟨5005, 5008, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_g1_8 :
    b5art5_00bbb_evBoxOk 6
      ⟨5008, 5011, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_g1_9 :
    b5art5_00bbb_evBoxOk 6
      ⟨5011, 5014, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_g1_10 :
    b5art5_00bbb_evBoxOk 6
      ⟨5014, 5017, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_g1_11 :
    b5art5_00bbb_evBoxOk 6
      ⟨5017, 5020, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_g1_12 :
    b5art5_00bbb_evBoxOk 6
      ⟨5020, 5023, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_g1_13 :
    b5art5_00bbb_evBoxOk 6
      ⟨5023, 5026, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_g1_14 :
    b5art5_00bbb_evBoxOk 6
      ⟨5026, 5029, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_g1_15 :
    b5art5_00bbb_evBoxOk 6
      ⟨5029, 5032, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private def b5art5_00bbb_ev6_g1_boxes : List EvenFastBox :=
  [⟨4984, 4987, 512, 24, 6, 1⟩, ⟨4987, 4990, 512, 24, 6, 1⟩, ⟨4990, 4993, 512, 24, 6, 1⟩,
   ⟨4993, 4996, 512, 24, 6, 1⟩, ⟨4996, 4999, 512, 24, 6, 1⟩, ⟨4999, 5002, 512, 24, 6, 1⟩,
   ⟨5002, 5005, 512, 24, 6, 1⟩, ⟨5005, 5008, 512, 24, 6, 1⟩, ⟨5008, 5011, 512, 24, 6, 1⟩,
   ⟨5011, 5014, 512, 24, 6, 1⟩, ⟨5014, 5017, 512, 24, 6, 1⟩, ⟨5017, 5020, 512, 24, 6, 1⟩,
   ⟨5020, 5023, 512, 24, 6, 1⟩, ⟨5023, 5026, 512, 24, 6, 1⟩, ⟨5026, 5029, 512, 24, 6, 1⟩,
   ⟨5029, 5032, 512, 24, 6, 1⟩]
private theorem b5art5_00bbb_ev6_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
      b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      6 48 1 5032 512 4984 512 b5art5_00bbb_ev6_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) b5art5_00bbb_ev6_g1_15 <|
  checkEvenSegFast_nil (by decide)

private theorem b5art5_00bbb_ev6_g1 :
    OnRect 124332 124416 331955 332040 240000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5art5_00bbb_alpha 48 1 6
        4984 512 5032 512) :=
  b5art5_00bbb_gEvenSeg 6 4984 512 (by decide) 5032 512 (by decide)
    b5art5_00bbb_ev6_g1_boxes rfl b5art5_00bbb_ev6_g1_ok

private theorem b5art5_00bbb_od0_g0_0 :
    b5art5_00bbb_odBoxOk 0
      ⟨3072, 3075, 1024, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od0_g0_1 :
    b5art5_00bbb_odBoxOk 0
      ⟨3075, 3081, 1024, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od0_g0_2 :
    b5art5_00bbb_odBoxOk 0
      ⟨3081, 3093, 1024, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od0_g0_3 :
    b5art5_00bbb_odBoxOk 0
      ⟨3093, 3117, 1024, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od0_g0_4 :
    b5art5_00bbb_odBoxOk 0
      ⟨3117, 3120, 1024, 51, 7, 1, false⟩ = true := by
  decide +kernel
private def b5art5_00bbb_od0_g0_boxes : List OddFastBox :=
  [⟨3072, 3075, 1024, 51, 16, 1, false⟩, ⟨3075, 3081, 1024, 51, 10, 1, false⟩,
   ⟨3081, 3093, 1024, 45, 9, 1, false⟩, ⟨3093, 3117, 1024, 45, 9, 1, false⟩,
   ⟨3117, 3120, 1024, 51, 7, 1, false⟩]
private theorem b5art5_00bbb_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 0 48 1 3120 1024 3072 1024 b5art5_00bbb_od0_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od0_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od0_g0_4 <|
  checkOddSegFast_nil (by decide)

private theorem b5art5_00bbb_od0_g0 :
    OnRect 124332 124416 331955 332040 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5art5_00bbb_alpha 48 1 0
        3072 1024 3120 1024) :=
  b5art5_00bbb_gOddSeg 0 3072 1024 (by decide) 3120 1024 (by decide)
    b5art5_00bbb_od0_g0_boxes rfl b5art5_00bbb_od0_g0_ok

private theorem b5art5_00bbb_od0_g1_0 :
    b5art5_00bbb_odBoxOk 0
      ⟨7567, 7599, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od0_g1_1 :
    b5art5_00bbb_odBoxOk 0
      ⟨7599, 7631, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od0_g1_2 :
    b5art5_00bbb_odBoxOk 0
      ⟨7631, 7647, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od0_g1_3 :
    b5art5_00bbb_odBoxOk 0
      ⟨7647, 7663, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od0_g1_4 :
    b5art5_00bbb_odBoxOk 0
      ⟨7663, 7679, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od0_g1_5 :
    b5art5_00bbb_odBoxOk 0
      ⟨7679, 7695, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od0_g1_6 :
    b5art5_00bbb_odBoxOk 0
      ⟨7695, 7711, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od0_g1_7 :
    b5art5_00bbb_odBoxOk 0
      ⟨7711, 7727, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od0_g1_8 :
    b5art5_00bbb_odBoxOk 0
      ⟨7727, 7743, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od0_g1_9 :
    b5art5_00bbb_odBoxOk 0
      ⟨7743, 7759, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od0_g1_10 :
    b5art5_00bbb_odBoxOk 0
      ⟨7759, 7775, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od0_g1_11 :
    b5art5_00bbb_odBoxOk 0
      ⟨7775, 7807, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od0_g1_12 :
    b5art5_00bbb_odBoxOk 0
      ⟨7807, 7823, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private def b5art5_00bbb_od0_g1_boxes : List OddFastBox :=
  [⟨7567, 7599, 1024, 41, 11, 1, false⟩, ⟨7599, 7631, 1024, 41, 11, 1, false⟩,
   ⟨7631, 7647, 1024, 41, 9, 1, false⟩, ⟨7647, 7663, 1024, 41, 9, 1, false⟩,
   ⟨7663, 7679, 1024, 41, 10, 1, false⟩, ⟨7679, 7695, 1024, 41, 10, 1, false⟩,
   ⟨7695, 7711, 1024, 41, 10, 1, false⟩, ⟨7711, 7727, 1024, 41, 10, 1, false⟩,
   ⟨7727, 7743, 1024, 41, 10, 1, false⟩, ⟨7743, 7759, 1024, 41, 9, 1, false⟩,
   ⟨7759, 7775, 1024, 41, 9, 1, false⟩, ⟨7775, 7807, 1024, 41, 12, 1, false⟩,
   ⟨7807, 7823, 1024, 41, 9, 1, false⟩]
private theorem b5art5_00bbb_od0_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 0 48 1 7823 1024 7567 1024 b5art5_00bbb_od0_g1_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od0_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od0_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od0_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od0_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od0_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od0_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od0_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od0_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od0_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od0_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od0_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od0_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od0_g1_12 <|
  checkOddSegFast_nil (by decide)

private theorem b5art5_00bbb_od0_g1 :
    OnRect 124332 124416 331955 332040 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5art5_00bbb_alpha 48 1 0
        7567 1024 7823 1024) :=
  b5art5_00bbb_gOddSeg 0 7567 1024 (by decide) 7823 1024 (by decide)
    b5art5_00bbb_od0_g1_boxes rfl b5art5_00bbb_od0_g1_ok

private theorem b5art5_00bbb_od1_g0_0 :
    b5art5_00bbb_odBoxOk 1
      ⟨512, 513, 256, 52, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_g0_1 :
    b5art5_00bbb_odBoxOk 1
      ⟨513, 515, 256, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_g0_2 :
    b5art5_00bbb_odBoxOk 1
      ⟨515, 516, 256, 52, 8, 1, true⟩ = true := by
  decide +kernel
private def b5art5_00bbb_od1_g0_boxes : List OddFastBox :=
  [⟨512, 513, 256, 52, 17, 4, true⟩, ⟨513, 515, 256, 46, 10, 1, true⟩,
   ⟨515, 516, 256, 52, 8, 1, true⟩]
private theorem b5art5_00bbb_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 1 48 1 516 256 512 256 b5art5_00bbb_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od1_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem b5art5_00bbb_od1_g0 :
    OnRect 124332 124416 331955 332040 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5art5_00bbb_alpha 48 1 1
        512 256 516 256) :=
  b5art5_00bbb_gOddSeg 1 512 256 (by decide) 516 256 (by decide)
    b5art5_00bbb_od1_g0_boxes rfl b5art5_00bbb_od1_g0_ok

private theorem b5art5_00bbb_od2_g0_0 :
    b5art5_00bbb_odBoxOk 2
      ⟨3449, 3513, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_1 :
    b5art5_00bbb_odBoxOk 2
      ⟨3513, 3545, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_2 :
    b5art5_00bbb_odBoxOk 2
      ⟨3545, 3577, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_3 :
    b5art5_00bbb_odBoxOk 2
      ⟨3577, 3609, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_4 :
    b5art5_00bbb_odBoxOk 2
      ⟨3609, 3641, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_5 :
    b5art5_00bbb_odBoxOk 2
      ⟨3641, 3657, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_6 :
    b5art5_00bbb_odBoxOk 2
      ⟨3657, 3673, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_7 :
    b5art5_00bbb_odBoxOk 2
      ⟨3673, 3689, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_8 :
    b5art5_00bbb_odBoxOk 2
      ⟨3689, 3705, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_9 :
    b5art5_00bbb_odBoxOk 2
      ⟨3705, 3721, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_10 :
    b5art5_00bbb_odBoxOk 2
      ⟨3721, 3737, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_11 :
    b5art5_00bbb_odBoxOk 2
      ⟨3737, 3753, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_12 :
    b5art5_00bbb_odBoxOk 2
      ⟨3753, 3769, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_13 :
    b5art5_00bbb_odBoxOk 2
      ⟨3769, 3785, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_14 :
    b5art5_00bbb_odBoxOk 2
      ⟨3785, 3801, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_15 :
    b5art5_00bbb_odBoxOk 2
      ⟨3801, 3809, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_16 :
    b5art5_00bbb_odBoxOk 2
      ⟨3809, 3817, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_17 :
    b5art5_00bbb_odBoxOk 2
      ⟨3817, 3825, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_18 :
    b5art5_00bbb_odBoxOk 2
      ⟨3825, 3833, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_19 :
    b5art5_00bbb_odBoxOk 2
      ⟨3833, 3841, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_20 :
    b5art5_00bbb_odBoxOk 2
      ⟨3841, 3849, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_21 :
    b5art5_00bbb_odBoxOk 2
      ⟨3849, 3857, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_22 :
    b5art5_00bbb_odBoxOk 2
      ⟨3857, 3865, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_23 :
    b5art5_00bbb_odBoxOk 2
      ⟨3865, 3873, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_24 :
    b5art5_00bbb_odBoxOk 2
      ⟨3873, 3881, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_25 :
    b5art5_00bbb_odBoxOk 2
      ⟨3881, 3889, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_26 :
    b5art5_00bbb_odBoxOk 2
      ⟨3889, 3897, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_27 :
    b5art5_00bbb_odBoxOk 2
      ⟨3897, 3905, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_28 :
    b5art5_00bbb_odBoxOk 2
      ⟨3905, 3913, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_29 :
    b5art5_00bbb_odBoxOk 2
      ⟨3913, 3921, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_30 :
    b5art5_00bbb_odBoxOk 2
      ⟨3921, 3929, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_31 :
    b5art5_00bbb_odBoxOk 2
      ⟨3929, 3937, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_32 :
    b5art5_00bbb_odBoxOk 2
      ⟨3937, 3945, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_33 :
    b5art5_00bbb_odBoxOk 2
      ⟨3945, 3953, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_34 :
    b5art5_00bbb_odBoxOk 2
      ⟨3953, 3961, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_35 :
    b5art5_00bbb_odBoxOk 2
      ⟨3961, 3969, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_36 :
    b5art5_00bbb_odBoxOk 2
      ⟨3969, 3977, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_37 :
    b5art5_00bbb_odBoxOk 2
      ⟨3977, 3985, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_38 :
    b5art5_00bbb_odBoxOk 2
      ⟨3985, 3993, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_39 :
    b5art5_00bbb_odBoxOk 2
      ⟨3993, 4001, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_40 :
    b5art5_00bbb_odBoxOk 2
      ⟨4001, 4009, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_41 :
    b5art5_00bbb_odBoxOk 2
      ⟨4009, 4017, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_42 :
    b5art5_00bbb_odBoxOk 2
      ⟨4017, 4025, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_43 :
    b5art5_00bbb_odBoxOk 2
      ⟨4025, 4033, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_44 :
    b5art5_00bbb_odBoxOk 2
      ⟨4033, 4041, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_45 :
    b5art5_00bbb_odBoxOk 2
      ⟨4041, 4049, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_46 :
    b5art5_00bbb_odBoxOk 2
      ⟨4049, 4057, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_47 :
    b5art5_00bbb_odBoxOk 2
      ⟨4057, 4065, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_48 :
    b5art5_00bbb_odBoxOk 2
      ⟨4065, 4073, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_49 :
    b5art5_00bbb_odBoxOk 2
      ⟨4073, 4081, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_50 :
    b5art5_00bbb_odBoxOk 2
      ⟨4081, 4089, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_51 :
    b5art5_00bbb_odBoxOk 2
      ⟨4089, 4097, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_52 :
    b5art5_00bbb_odBoxOk 2
      ⟨4097, 4113, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_53 :
    b5art5_00bbb_odBoxOk 2
      ⟨4113, 4129, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_54 :
    b5art5_00bbb_odBoxOk 2
      ⟨4129, 4145, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_55 :
    b5art5_00bbb_odBoxOk 2
      ⟨4145, 4161, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_56 :
    b5art5_00bbb_odBoxOk 2
      ⟨4161, 4177, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_57 :
    b5art5_00bbb_odBoxOk 2
      ⟨4177, 4193, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_58 :
    b5art5_00bbb_odBoxOk 2
      ⟨4193, 4209, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_59 :
    b5art5_00bbb_odBoxOk 2
      ⟨4209, 4225, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_60 :
    b5art5_00bbb_odBoxOk 2
      ⟨4225, 4241, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_61 :
    b5art5_00bbb_odBoxOk 2
      ⟨4241, 4249, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_62 :
    b5art5_00bbb_odBoxOk 2
      ⟨4249, 4257, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_63 :
    b5art5_00bbb_odBoxOk 2
      ⟨4257, 4265, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_64 :
    b5art5_00bbb_odBoxOk 2
      ⟨4265, 4273, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_65 :
    b5art5_00bbb_odBoxOk 2
      ⟨4273, 4281, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_66 :
    b5art5_00bbb_odBoxOk 2
      ⟨4281, 4289, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_67 :
    b5art5_00bbb_odBoxOk 2
      ⟨4289, 4297, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_68 :
    b5art5_00bbb_odBoxOk 2
      ⟨4297, 4305, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_69 :
    b5art5_00bbb_odBoxOk 2
      ⟨4305, 4313, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_70 :
    b5art5_00bbb_odBoxOk 2
      ⟨4313, 4321, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_71 :
    b5art5_00bbb_odBoxOk 2
      ⟨4321, 4329, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_72 :
    b5art5_00bbb_odBoxOk 2
      ⟨4329, 4337, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_73 :
    b5art5_00bbb_odBoxOk 2
      ⟨4337, 4345, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_74 :
    b5art5_00bbb_odBoxOk 2
      ⟨4345, 4353, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_75 :
    b5art5_00bbb_odBoxOk 2
      ⟨4353, 4361, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_76 :
    b5art5_00bbb_odBoxOk 2
      ⟨4361, 4369, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_77 :
    b5art5_00bbb_odBoxOk 2
      ⟨4369, 4377, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_78 :
    b5art5_00bbb_odBoxOk 2
      ⟨4377, 4385, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_79 :
    b5art5_00bbb_odBoxOk 2
      ⟨4385, 4393, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_80 :
    b5art5_00bbb_odBoxOk 2
      ⟨4393, 4401, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_81 :
    b5art5_00bbb_odBoxOk 2
      ⟨4401, 4409, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_82 :
    b5art5_00bbb_odBoxOk 2
      ⟨4409, 4417, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_83 :
    b5art5_00bbb_odBoxOk 2
      ⟨4417, 4425, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_84 :
    b5art5_00bbb_odBoxOk 2
      ⟨4425, 4433, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_85 :
    b5art5_00bbb_odBoxOk 2
      ⟨4433, 4441, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_86 :
    b5art5_00bbb_odBoxOk 2
      ⟨4441, 4449, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_87 :
    b5art5_00bbb_odBoxOk 2
      ⟨4449, 4457, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_88 :
    b5art5_00bbb_odBoxOk 2
      ⟨4457, 4465, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_89 :
    b5art5_00bbb_odBoxOk 2
      ⟨4465, 4473, 1024, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_90 :
    b5art5_00bbb_odBoxOk 2
      ⟨4473, 4481, 1024, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_91 :
    b5art5_00bbb_odBoxOk 2
      ⟨4481, 4485, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_92 :
    b5art5_00bbb_odBoxOk 2
      ⟨4485, 4489, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_93 :
    b5art5_00bbb_odBoxOk 2
      ⟨4489, 4493, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_94 :
    b5art5_00bbb_odBoxOk 2
      ⟨4493, 4497, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_95 :
    b5art5_00bbb_odBoxOk 2
      ⟨4497, 4501, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_96 :
    b5art5_00bbb_odBoxOk 2
      ⟨4501, 4505, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_97 :
    b5art5_00bbb_odBoxOk 2
      ⟨4505, 4509, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_98 :
    b5art5_00bbb_odBoxOk 2
      ⟨4509, 4513, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_99 :
    b5art5_00bbb_odBoxOk 2
      ⟨4513, 4517, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_100 :
    b5art5_00bbb_odBoxOk 2
      ⟨4517, 4525, 1024, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_101 :
    b5art5_00bbb_odBoxOk 2
      ⟨4525, 4533, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_102 :
    b5art5_00bbb_odBoxOk 2
      ⟨4533, 4541, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_103 :
    b5art5_00bbb_odBoxOk 2
      ⟨4541, 4549, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_104 :
    b5art5_00bbb_odBoxOk 2
      ⟨4549, 4557, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_105 :
    b5art5_00bbb_odBoxOk 2
      ⟨4557, 4565, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_106 :
    b5art5_00bbb_odBoxOk 2
      ⟨4565, 4573, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_107 :
    b5art5_00bbb_odBoxOk 2
      ⟨4573, 4581, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_108 :
    b5art5_00bbb_odBoxOk 2
      ⟨4581, 4589, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_109 :
    b5art5_00bbb_odBoxOk 2
      ⟨4589, 4597, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_110 :
    b5art5_00bbb_odBoxOk 2
      ⟨4597, 4605, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_111 :
    b5art5_00bbb_odBoxOk 2
      ⟨4605, 4613, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_112 :
    b5art5_00bbb_odBoxOk 2
      ⟨4613, 4621, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_113 :
    b5art5_00bbb_odBoxOk 2
      ⟨4621, 4629, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_114 :
    b5art5_00bbb_odBoxOk 2
      ⟨4629, 4637, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_115 :
    b5art5_00bbb_odBoxOk 2
      ⟨4637, 4645, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_116 :
    b5art5_00bbb_odBoxOk 2
      ⟨4645, 4653, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_117 :
    b5art5_00bbb_odBoxOk 2
      ⟨4653, 4661, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_118 :
    b5art5_00bbb_odBoxOk 2
      ⟨4661, 4669, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_119 :
    b5art5_00bbb_odBoxOk 2
      ⟨4669, 4685, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_120 :
    b5art5_00bbb_odBoxOk 2
      ⟨4685, 4701, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_121 :
    b5art5_00bbb_odBoxOk 2
      ⟨4701, 4717, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_122 :
    b5art5_00bbb_odBoxOk 2
      ⟨4717, 4733, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_123 :
    b5art5_00bbb_odBoxOk 2
      ⟨4733, 4749, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_124 :
    b5art5_00bbb_odBoxOk 2
      ⟨4749, 4765, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_125 :
    b5art5_00bbb_odBoxOk 2
      ⟨4765, 4781, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_126 :
    b5art5_00bbb_odBoxOk 2
      ⟨4781, 4797, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_127 :
    b5art5_00bbb_odBoxOk 2
      ⟨4797, 4813, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_128 :
    b5art5_00bbb_odBoxOk 2
      ⟨4813, 4829, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_129 :
    b5art5_00bbb_odBoxOk 2
      ⟨4829, 4845, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_130 :
    b5art5_00bbb_odBoxOk 2
      ⟨4845, 4861, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_131 :
    b5art5_00bbb_odBoxOk 2
      ⟨4861, 4877, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_132 :
    b5art5_00bbb_odBoxOk 2
      ⟨4877, 4893, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_133 :
    b5art5_00bbb_odBoxOk 2
      ⟨4893, 4909, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_134 :
    b5art5_00bbb_odBoxOk 2
      ⟨4909, 4925, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_135 :
    b5art5_00bbb_odBoxOk 2
      ⟨4925, 4941, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_136 :
    b5art5_00bbb_odBoxOk 2
      ⟨4941, 4957, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_137 :
    b5art5_00bbb_odBoxOk 2
      ⟨4957, 4973, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_138 :
    b5art5_00bbb_odBoxOk 2
      ⟨4973, 4989, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_139 :
    b5art5_00bbb_odBoxOk 2
      ⟨4989, 5021, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_140 :
    b5art5_00bbb_odBoxOk 2
      ⟨5021, 5053, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_141 :
    b5art5_00bbb_odBoxOk 2
      ⟨5053, 5085, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_142 :
    b5art5_00bbb_odBoxOk 2
      ⟨5085, 5117, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_143 :
    b5art5_00bbb_odBoxOk 2
      ⟨5117, 5149, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_144 :
    b5art5_00bbb_odBoxOk 2
      ⟨5149, 5181, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_145 :
    b5art5_00bbb_odBoxOk 2
      ⟨5181, 5213, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_146 :
    b5art5_00bbb_odBoxOk 2
      ⟨5213, 5245, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_147 :
    b5art5_00bbb_odBoxOk 2
      ⟨5245, 5277, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_148 :
    b5art5_00bbb_odBoxOk 2
      ⟨5277, 5309, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_149 :
    b5art5_00bbb_odBoxOk 2
      ⟨5309, 5341, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_150 :
    b5art5_00bbb_odBoxOk 2
      ⟨5341, 5373, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_151 :
    b5art5_00bbb_odBoxOk 2
      ⟨5373, 5405, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_152 :
    b5art5_00bbb_odBoxOk 2
      ⟨5405, 5437, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_153 :
    b5art5_00bbb_odBoxOk 2
      ⟨5437, 5469, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_154 :
    b5art5_00bbb_odBoxOk 2
      ⟨5469, 5501, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_155 :
    b5art5_00bbb_odBoxOk 2
      ⟨5501, 5533, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_156 :
    b5art5_00bbb_odBoxOk 2
      ⟨5533, 5565, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_157 :
    b5art5_00bbb_odBoxOk 2
      ⟨5565, 5597, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_158 :
    b5art5_00bbb_odBoxOk 2
      ⟨5597, 5629, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_159 :
    b5art5_00bbb_odBoxOk 2
      ⟨5629, 5661, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_160 :
    b5art5_00bbb_odBoxOk 2
      ⟨5661, 5693, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_161 :
    b5art5_00bbb_odBoxOk 2
      ⟨5693, 5725, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_162 :
    b5art5_00bbb_odBoxOk 2
      ⟨5725, 5757, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_163 :
    b5art5_00bbb_odBoxOk 2
      ⟨5757, 5789, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_164 :
    b5art5_00bbb_odBoxOk 2
      ⟨5789, 5821, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_165 :
    b5art5_00bbb_odBoxOk 2
      ⟨5821, 5853, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_166 :
    b5art5_00bbb_odBoxOk 2
      ⟨5853, 5885, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_167 :
    b5art5_00bbb_odBoxOk 2
      ⟨5885, 5917, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_168 :
    b5art5_00bbb_odBoxOk 2
      ⟨5917, 5949, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_169 :
    b5art5_00bbb_odBoxOk 2
      ⟨5949, 5981, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_170 :
    b5art5_00bbb_odBoxOk 2
      ⟨5981, 6013, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_171 :
    b5art5_00bbb_odBoxOk 2
      ⟨6013, 6045, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_172 :
    b5art5_00bbb_odBoxOk 2
      ⟨6045, 6077, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_173 :
    b5art5_00bbb_odBoxOk 2
      ⟨6077, 6107, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_g0_174 :
    b5art5_00bbb_odBoxOk 2
      ⟨6107, 6137, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private def b5art5_00bbb_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3449, 3513, 1024, 45, 12, 1, true⟩, ⟨3513, 3545, 1024, 45, 11, 1, true⟩,
   ⟨3545, 3577, 1024, 45, 11, 1, true⟩, ⟨3577, 3609, 1024, 45, 11, 1, true⟩,
   ⟨3609, 3641, 1024, 45, 14, 1, false⟩, ⟨3641, 3657, 1024, 45, 11, 1, false⟩,
   ⟨3657, 3673, 1024, 45, 11, 1, false⟩, ⟨3673, 3689, 1024, 45, 12, 1, false⟩,
   ⟨3689, 3705, 1024, 45, 12, 1, false⟩, ⟨3705, 3721, 1024, 45, 12, 1, false⟩,
   ⟨3721, 3737, 1024, 45, 12, 1, false⟩, ⟨3737, 3753, 1024, 45, 13, 1, false⟩,
   ⟨3753, 3769, 1024, 45, 13, 1, false⟩, ⟨3769, 3785, 1024, 45, 14, 1, false⟩,
   ⟨3785, 3801, 1024, 45, 14, 1, false⟩, ⟨3801, 3809, 1024, 45, 13, 1, false⟩,
   ⟨3809, 3817, 1024, 45, 13, 1, false⟩, ⟨3817, 3825, 1024, 45, 13, 1, false⟩,
   ⟨3825, 3833, 1024, 45, 13, 1, false⟩, ⟨3833, 3841, 1024, 45, 13, 1, false⟩,
   ⟨3841, 3849, 1024, 45, 14, 1, false⟩, ⟨3849, 3857, 1024, 45, 14, 1, false⟩,
   ⟨3857, 3865, 1024, 45, 14, 1, false⟩, ⟨3865, 3873, 1024, 45, 15, 1, false⟩,
   ⟨3873, 3881, 1024, 45, 15, 1, false⟩, ⟨3881, 3889, 1024, 45, 15, 1, false⟩,
   ⟨3889, 3897, 1024, 45, 15, 1, false⟩, ⟨3897, 3905, 1024, 45, 15, 1, false⟩,
   ⟨3905, 3913, 1024, 45, 15, 1, false⟩, ⟨3913, 3921, 1024, 45, 15, 1, false⟩,
   ⟨3921, 3929, 1024, 45, 15, 1, false⟩, ⟨3929, 3937, 1024, 45, 15, 1, false⟩,
   ⟨3937, 3945, 1024, 45, 15, 1, false⟩, ⟨3945, 3953, 1024, 45, 15, 1, false⟩,
   ⟨3953, 3961, 1024, 45, 15, 1, false⟩, ⟨3961, 3969, 1024, 45, 14, 1, false⟩,
   ⟨3969, 3977, 1024, 45, 14, 1, false⟩, ⟨3977, 3985, 1024, 45, 14, 1, false⟩,
   ⟨3985, 3993, 1024, 45, 14, 1, false⟩, ⟨3993, 4001, 1024, 45, 14, 1, false⟩,
   ⟨4001, 4009, 1024, 45, 14, 1, false⟩, ⟨4009, 4017, 1024, 45, 13, 1, false⟩,
   ⟨4017, 4025, 1024, 45, 13, 1, false⟩, ⟨4025, 4033, 1024, 45, 13, 1, false⟩,
   ⟨4033, 4041, 1024, 45, 13, 1, false⟩, ⟨4041, 4049, 1024, 45, 13, 1, false⟩,
   ⟨4049, 4057, 1024, 45, 13, 1, false⟩, ⟨4057, 4065, 1024, 45, 13, 1, false⟩,
   ⟨4065, 4073, 1024, 45, 13, 1, false⟩, ⟨4073, 4081, 1024, 45, 13, 1, false⟩,
   ⟨4081, 4089, 1024, 45, 13, 1, false⟩, ⟨4089, 4097, 1024, 45, 13, 1, false⟩,
   ⟨4097, 4113, 1024, 44, 16, 1, false⟩, ⟨4113, 4129, 1024, 44, 15, 1, false⟩,
   ⟨4129, 4145, 1024, 44, 15, 1, false⟩, ⟨4145, 4161, 1024, 44, 15, 1, false⟩,
   ⟨4161, 4177, 1024, 44, 15, 1, false⟩, ⟨4177, 4193, 1024, 44, 15, 1, false⟩,
   ⟨4193, 4209, 1024, 44, 15, 1, false⟩, ⟨4209, 4225, 1024, 44, 15, 1, false⟩]
private def b5art5_00bbb_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4225, 4241, 1024, 44, 16, 1, false⟩, ⟨4241, 4249, 1024, 44, 13, 1, false⟩,
   ⟨4249, 4257, 1024, 44, 13, 1, false⟩, ⟨4257, 4265, 1024, 44, 13, 1, false⟩,
   ⟨4265, 4273, 1024, 44, 13, 1, false⟩, ⟨4273, 4281, 1024, 44, 13, 1, false⟩,
   ⟨4281, 4289, 1024, 44, 13, 1, false⟩, ⟨4289, 4297, 1024, 44, 13, 1, false⟩,
   ⟨4297, 4305, 1024, 44, 13, 1, false⟩, ⟨4305, 4313, 1024, 44, 13, 1, false⟩,
   ⟨4313, 4321, 1024, 44, 13, 1, false⟩, ⟨4321, 4329, 1024, 44, 13, 1, false⟩,
   ⟨4329, 4337, 1024, 44, 13, 1, false⟩, ⟨4337, 4345, 1024, 44, 13, 1, false⟩,
   ⟨4345, 4353, 1024, 44, 13, 1, false⟩, ⟨4353, 4361, 1024, 44, 13, 1, false⟩,
   ⟨4361, 4369, 1024, 44, 14, 1, false⟩, ⟨4369, 4377, 1024, 44, 14, 1, false⟩,
   ⟨4377, 4385, 1024, 44, 14, 1, false⟩, ⟨4385, 4393, 1024, 44, 14, 1, false⟩,
   ⟨4393, 4401, 1024, 44, 14, 1, false⟩, ⟨4401, 4409, 1024, 44, 14, 1, false⟩,
   ⟨4409, 4417, 1024, 44, 14, 1, false⟩, ⟨4417, 4425, 1024, 44, 15, 1, false⟩,
   ⟨4425, 4433, 1024, 44, 15, 1, false⟩, ⟨4433, 4441, 1024, 44, 15, 1, false⟩,
   ⟨4441, 4449, 1024, 44, 15, 1, false⟩, ⟨4449, 4457, 1024, 44, 15, 1, false⟩,
   ⟨4457, 4465, 1024, 44, 16, 1, false⟩, ⟨4465, 4473, 1024, 44, 17, 1, false⟩,
   ⟨4473, 4481, 1024, 44, 17, 1, false⟩, ⟨4481, 4485, 1024, 50, 14, 1, false⟩,
   ⟨4485, 4489, 1024, 50, 14, 1, false⟩, ⟨4489, 4493, 1024, 50, 14, 1, false⟩,
   ⟨4493, 4497, 1024, 50, 14, 1, false⟩, ⟨4497, 4501, 1024, 50, 14, 1, false⟩,
   ⟨4501, 4505, 1024, 50, 14, 1, false⟩, ⟨4505, 4509, 1024, 50, 14, 1, false⟩,
   ⟨4509, 4513, 1024, 50, 14, 1, false⟩, ⟨4513, 4517, 1024, 50, 14, 1, false⟩,
   ⟨4517, 4525, 1024, 44, 17, 1, false⟩, ⟨4525, 4533, 1024, 44, 16, 1, false⟩,
   ⟨4533, 4541, 1024, 44, 16, 1, false⟩, ⟨4541, 4549, 1024, 44, 15, 1, false⟩,
   ⟨4549, 4557, 1024, 44, 15, 1, false⟩, ⟨4557, 4565, 1024, 44, 15, 1, false⟩,
   ⟨4565, 4573, 1024, 44, 14, 1, false⟩, ⟨4573, 4581, 1024, 44, 14, 1, false⟩,
   ⟨4581, 4589, 1024, 44, 14, 1, false⟩, ⟨4589, 4597, 1024, 44, 14, 1, false⟩,
   ⟨4597, 4605, 1024, 44, 13, 1, false⟩, ⟨4605, 4613, 1024, 44, 13, 1, false⟩,
   ⟨4613, 4621, 1024, 44, 13, 1, false⟩, ⟨4621, 4629, 1024, 44, 13, 1, false⟩,
   ⟨4629, 4637, 1024, 44, 13, 1, false⟩, ⟨4637, 4645, 1024, 44, 13, 1, false⟩,
   ⟨4645, 4653, 1024, 44, 13, 1, false⟩, ⟨4653, 4661, 1024, 44, 13, 1, false⟩,
   ⟨4661, 4669, 1024, 44, 13, 1, false⟩, ⟨4669, 4685, 1024, 44, 15, 1, false⟩]
private def b5art5_00bbb_od2_g0_boxes_c2 : List OddFastBox :=
  [⟨4685, 4701, 1024, 44, 14, 1, false⟩, ⟨4701, 4717, 1024, 44, 13, 1, false⟩,
   ⟨4717, 4733, 1024, 44, 13, 1, false⟩, ⟨4733, 4749, 1024, 44, 13, 1, false⟩,
   ⟨4749, 4765, 1024, 44, 13, 1, false⟩, ⟨4765, 4781, 1024, 44, 12, 1, false⟩,
   ⟨4781, 4797, 1024, 44, 12, 1, false⟩, ⟨4797, 4813, 1024, 44, 12, 1, false⟩,
   ⟨4813, 4829, 1024, 44, 12, 1, false⟩, ⟨4829, 4845, 1024, 44, 12, 1, false⟩,
   ⟨4845, 4861, 1024, 44, 11, 1, false⟩, ⟨4861, 4877, 1024, 44, 11, 1, false⟩,
   ⟨4877, 4893, 1024, 44, 11, 1, false⟩, ⟨4893, 4909, 1024, 44, 11, 1, false⟩,
   ⟨4909, 4925, 1024, 44, 11, 1, false⟩, ⟨4925, 4941, 1024, 44, 11, 1, false⟩,
   ⟨4941, 4957, 1024, 44, 11, 1, false⟩, ⟨4957, 4973, 1024, 44, 11, 1, false⟩,
   ⟨4973, 4989, 1024, 44, 11, 1, false⟩, ⟨4989, 5021, 1024, 44, 14, 1, false⟩,
   ⟨5021, 5053, 1024, 44, 13, 1, false⟩, ⟨5053, 5085, 1024, 44, 12, 1, false⟩,
   ⟨5085, 5117, 1024, 44, 12, 1, false⟩, ⟨5117, 5149, 1024, 44, 11, 1, false⟩,
   ⟨5149, 5181, 1024, 43, 11, 1, false⟩, ⟨5181, 5213, 1024, 43, 11, 1, false⟩,
   ⟨5213, 5245, 1024, 43, 11, 1, false⟩, ⟨5245, 5277, 1024, 43, 11, 1, false⟩,
   ⟨5277, 5309, 1024, 43, 11, 1, false⟩, ⟨5309, 5341, 1024, 43, 11, 1, false⟩,
   ⟨5341, 5373, 1024, 43, 11, 1, false⟩, ⟨5373, 5405, 1024, 43, 11, 1, false⟩,
   ⟨5405, 5437, 1024, 43, 11, 1, false⟩, ⟨5437, 5469, 1024, 43, 10, 1, false⟩,
   ⟨5469, 5501, 1024, 43, 10, 1, false⟩, ⟨5501, 5533, 1024, 43, 10, 1, false⟩,
   ⟨5533, 5565, 1024, 43, 10, 1, false⟩, ⟨5565, 5597, 1024, 43, 10, 1, false⟩,
   ⟨5597, 5629, 1024, 43, 10, 1, false⟩, ⟨5629, 5661, 1024, 43, 10, 1, false⟩,
   ⟨5661, 5693, 1024, 43, 10, 1, false⟩, ⟨5693, 5725, 1024, 43, 10, 1, false⟩,
   ⟨5725, 5757, 1024, 43, 9, 1, false⟩, ⟨5757, 5789, 1024, 43, 9, 1, false⟩,
   ⟨5789, 5821, 1024, 43, 9, 1, false⟩, ⟨5821, 5853, 1024, 43, 9, 1, false⟩,
   ⟨5853, 5885, 1024, 43, 9, 1, false⟩, ⟨5885, 5917, 1024, 43, 9, 1, false⟩,
   ⟨5917, 5949, 1024, 43, 9, 1, false⟩, ⟨5949, 5981, 1024, 43, 9, 1, false⟩,
   ⟨5981, 6013, 1024, 43, 9, 1, false⟩, ⟨6013, 6045, 1024, 43, 9, 1, false⟩,
   ⟨6045, 6077, 1024, 43, 9, 1, false⟩, ⟨6077, 6107, 1024, 43, 9, 1, false⟩,
   ⟨6107, 6137, 1024, 43, 9, 1, false⟩]
private def b5art5_00bbb_od2_g0_boxes : List OddFastBox :=
  b5art5_00bbb_od2_g0_boxes_c0 ++ b5art5_00bbb_od2_g0_boxes_c1 ++ b5art5_00bbb_od2_g0_boxes_c2
private theorem b5art5_00bbb_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 2 48 1 6137 1024
      4225 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 2 48 1 6137 1024
      3449 1024 (b5art5_00bbb_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_59 <|
  hr
private theorem b5art5_00bbb_od2_g0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 2 48 1 6137 1024
      4685 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 2 48 1 6137 1024
      4225 1024 (b5art5_00bbb_od2_g0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_116 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_117 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_118 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_119 <|
  hr
private theorem b5art5_00bbb_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 2 48 1 6137 1024
      4685 1024 b5art5_00bbb_od2_g0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_120 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_121 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_122 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_123 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_124 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_125 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_126 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_127 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_128 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_129 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_130 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_131 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_132 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_133 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_134 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_135 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_136 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_137 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_138 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_139 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_140 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_141 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_142 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_143 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_144 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_145 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_146 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_147 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_148 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_149 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_150 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_151 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_152 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_153 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_154 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_155 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_156 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_157 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_158 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_159 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_160 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_161 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_162 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_163 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_164 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_165 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_166 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_167 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_168 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_169 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_170 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_171 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_172 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_173 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od2_g0_174 <|
  checkOddSegFast_nil (by decide)
private theorem b5art5_00bbb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 2 48 1 6137 1024
      3449 1024 b5art5_00bbb_od2_g0_boxes = true :=
  b5art5_00bbb_od2_g0_ok_s0 <|
  b5art5_00bbb_od2_g0_ok_s1 <|
  b5art5_00bbb_od2_g0_ok_last

private theorem b5art5_00bbb_od2_g0 :
    OnRect 124332 124416 331955 332040 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5art5_00bbb_alpha 48 1 2
        3449 1024 6137 1024) :=
  b5art5_00bbb_gOddSeg 2 3449 1024 (by decide) 6137 1024 (by decide)
    b5art5_00bbb_od2_g0_boxes rfl b5art5_00bbb_od2_g0_ok

private theorem b5art5_00bbb_od3_g0_0 :
    b5art5_00bbb_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_1 :
    b5art5_00bbb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_2 :
    b5art5_00bbb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_3 :
    b5art5_00bbb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_4 :
    b5art5_00bbb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_5 :
    b5art5_00bbb_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_6 :
    b5art5_00bbb_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_7 :
    b5art5_00bbb_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_8 :
    b5art5_00bbb_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_9 :
    b5art5_00bbb_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_10 :
    b5art5_00bbb_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_11 :
    b5art5_00bbb_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_12 :
    b5art5_00bbb_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_13 :
    b5art5_00bbb_odBoxOk 3
      ⟨141, 142, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_14 :
    b5art5_00bbb_odBoxOk 3
      ⟨142, 143, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_15 :
    b5art5_00bbb_odBoxOk 3
      ⟨143, 144, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_16 :
    b5art5_00bbb_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_17 :
    b5art5_00bbb_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_18 :
    b5art5_00bbb_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_19 :
    b5art5_00bbb_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_20 :
    b5art5_00bbb_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_21 :
    b5art5_00bbb_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_22 :
    b5art5_00bbb_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_23 :
    b5art5_00bbb_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_24 :
    b5art5_00bbb_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_25 :
    b5art5_00bbb_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_26 :
    b5art5_00bbb_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_27 :
    b5art5_00bbb_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_28 :
    b5art5_00bbb_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_29 :
    b5art5_00bbb_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_30 :
    b5art5_00bbb_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_31 :
    b5art5_00bbb_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_32 :
    b5art5_00bbb_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_33 :
    b5art5_00bbb_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_34 :
    b5art5_00bbb_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_35 :
    b5art5_00bbb_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_36 :
    b5art5_00bbb_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_37 :
    b5art5_00bbb_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_38 :
    b5art5_00bbb_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_39 :
    b5art5_00bbb_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_40 :
    b5art5_00bbb_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_41 :
    b5art5_00bbb_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_42 :
    b5art5_00bbb_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_43 :
    b5art5_00bbb_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_44 :
    b5art5_00bbb_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_45 :
    b5art5_00bbb_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_46 :
    b5art5_00bbb_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_47 :
    b5art5_00bbb_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_48 :
    b5art5_00bbb_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_49 :
    b5art5_00bbb_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_50 :
    b5art5_00bbb_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_51 :
    b5art5_00bbb_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_52 :
    b5art5_00bbb_odBoxOk 3
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_53 :
    b5art5_00bbb_odBoxOk 3
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_54 :
    b5art5_00bbb_odBoxOk 3
      ⟨326, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_55 :
    b5art5_00bbb_odBoxOk 3
      ⟨327, 329, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_56 :
    b5art5_00bbb_odBoxOk 3
      ⟨329, 331, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_57 :
    b5art5_00bbb_odBoxOk 3
      ⟨331, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_58 :
    b5art5_00bbb_odBoxOk 3
      ⟨333, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_59 :
    b5art5_00bbb_odBoxOk 3
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_60 :
    b5art5_00bbb_odBoxOk 3
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_61 :
    b5art5_00bbb_odBoxOk 3
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_62 :
    b5art5_00bbb_odBoxOk 3
      ⟨341, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_63 :
    b5art5_00bbb_odBoxOk 3
      ⟨343, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_64 :
    b5art5_00bbb_odBoxOk 3
      ⟨345, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od3_g0_65 :
    b5art5_00bbb_odBoxOk 3
      ⟨347, 350, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def b5art5_00bbb_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 12, 1, true⟩,
   ⟨134, 135, 32, 44, 12, 1, true⟩, ⟨135, 136, 32, 44, 12, 1, true⟩,
   ⟨136, 137, 32, 44, 13, 1, true⟩, ⟨137, 138, 32, 44, 13, 1, true⟩,
   ⟨138, 139, 32, 44, 13, 1, true⟩, ⟨139, 140, 32, 44, 14, 1, true⟩,
   ⟨140, 141, 32, 44, 14, 1, true⟩, ⟨141, 142, 32, 44, 15, 1, true⟩,
   ⟨142, 143, 32, 44, 16, 1, true⟩, ⟨143, 144, 32, 44, 15, 4, true⟩,
   ⟨288, 289, 64, 44, 12, 1, false⟩, ⟨289, 290, 64, 44, 12, 1, false⟩,
   ⟨290, 291, 64, 44, 12, 1, false⟩, ⟨291, 292, 64, 44, 12, 1, false⟩,
   ⟨292, 293, 64, 44, 12, 1, false⟩, ⟨293, 294, 64, 44, 12, 1, false⟩,
   ⟨294, 295, 64, 44, 12, 1, false⟩, ⟨295, 296, 64, 44, 12, 1, false⟩,
   ⟨296, 297, 64, 44, 12, 1, false⟩, ⟨297, 298, 64, 44, 12, 1, false⟩,
   ⟨298, 299, 64, 44, 12, 1, false⟩, ⟨299, 300, 64, 44, 12, 1, false⟩,
   ⟨300, 301, 64, 44, 12, 1, false⟩, ⟨301, 302, 64, 44, 12, 1, false⟩,
   ⟨302, 303, 64, 44, 12, 1, false⟩, ⟨303, 304, 64, 44, 12, 1, false⟩,
   ⟨304, 305, 64, 44, 12, 1, false⟩, ⟨305, 306, 64, 44, 12, 1, false⟩,
   ⟨306, 307, 64, 44, 12, 1, false⟩, ⟨307, 308, 64, 44, 12, 1, false⟩,
   ⟨308, 309, 64, 44, 12, 1, false⟩, ⟨309, 310, 64, 44, 12, 1, false⟩,
   ⟨310, 311, 64, 44, 12, 1, false⟩, ⟨311, 312, 64, 44, 12, 1, false⟩,
   ⟨312, 313, 64, 44, 12, 1, false⟩, ⟨313, 314, 64, 44, 12, 1, false⟩,
   ⟨314, 315, 64, 44, 12, 1, false⟩, ⟨315, 316, 64, 44, 12, 1, false⟩,
   ⟨316, 317, 64, 44, 12, 1, false⟩, ⟨317, 318, 64, 44, 12, 1, false⟩,
   ⟨318, 319, 64, 44, 12, 1, false⟩, ⟨319, 320, 64, 44, 12, 1, false⟩,
   ⟨320, 321, 64, 43, 12, 1, false⟩, ⟨321, 322, 64, 43, 12, 1, false⟩,
   ⟨322, 323, 64, 43, 12, 1, false⟩, ⟨323, 324, 64, 43, 12, 1, false⟩,
   ⟨324, 325, 64, 43, 12, 1, false⟩, ⟨325, 326, 64, 43, 12, 1, false⟩,
   ⟨326, 327, 64, 43, 12, 1, false⟩, ⟨327, 329, 64, 43, 14, 1, false⟩,
   ⟨329, 331, 64, 43, 13, 1, false⟩, ⟨331, 333, 64, 43, 12, 1, false⟩,
   ⟨333, 335, 64, 43, 12, 1, false⟩, ⟨335, 337, 64, 43, 11, 1, false⟩,
   ⟨337, 339, 64, 43, 11, 1, false⟩, ⟨339, 341, 64, 43, 11, 1, false⟩,
   ⟨341, 343, 64, 43, 10, 1, false⟩, ⟨343, 345, 64, 43, 10, 1, false⟩,
   ⟨345, 347, 64, 43, 10, 1, false⟩, ⟨347, 350, 64, 43, 10, 1, false⟩]
private theorem b5art5_00bbb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 3 48 1 350 64 128 32 b5art5_00bbb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od3_g0_65 <|
  checkOddSegFast_nil (by decide)

private theorem b5art5_00bbb_od3_g0 :
    OnRect 124332 124416 331955 332040 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5art5_00bbb_alpha 48 1 3
        128 32 350 64) :=
  b5art5_00bbb_gOddSeg 3 128 32 (by decide) 350 64 (by decide)
    b5art5_00bbb_od3_g0_boxes rfl b5art5_00bbb_od3_g0_ok

private theorem b5art5_00bbb_od4_g0_0 :
    b5art5_00bbb_odBoxOk 4
      ⟨3047, 3059, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_1 :
    b5art5_00bbb_odBoxOk 4
      ⟨3059, 3071, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_2 :
    b5art5_00bbb_odBoxOk 4
      ⟨3071, 3083, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_3 :
    b5art5_00bbb_odBoxOk 4
      ⟨3083, 3095, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_4 :
    b5art5_00bbb_odBoxOk 4
      ⟨3095, 3107, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_5 :
    b5art5_00bbb_odBoxOk 4
      ⟨3107, 3113, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_6 :
    b5art5_00bbb_odBoxOk 4
      ⟨3113, 3119, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_7 :
    b5art5_00bbb_odBoxOk 4
      ⟨3119, 3125, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_8 :
    b5art5_00bbb_odBoxOk 4
      ⟨3125, 3131, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_9 :
    b5art5_00bbb_odBoxOk 4
      ⟨3131, 3137, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_10 :
    b5art5_00bbb_odBoxOk 4
      ⟨3137, 3143, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_11 :
    b5art5_00bbb_odBoxOk 4
      ⟨3143, 3149, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_12 :
    b5art5_00bbb_odBoxOk 4
      ⟨3149, 3155, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_13 :
    b5art5_00bbb_odBoxOk 4
      ⟨3155, 3161, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_14 :
    b5art5_00bbb_odBoxOk 4
      ⟨3161, 3167, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_15 :
    b5art5_00bbb_odBoxOk 4
      ⟨3167, 3173, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_16 :
    b5art5_00bbb_odBoxOk 4
      ⟨3173, 3179, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_17 :
    b5art5_00bbb_odBoxOk 4
      ⟨3179, 3191, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_18 :
    b5art5_00bbb_odBoxOk 4
      ⟨3191, 3203, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_19 :
    b5art5_00bbb_odBoxOk 4
      ⟨3203, 3215, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_20 :
    b5art5_00bbb_odBoxOk 4
      ⟨3215, 3227, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od4_g0_21 :
    b5art5_00bbb_odBoxOk 4
      ⟨3227, 3239, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def b5art5_00bbb_od4_g0_boxes : List OddFastBox :=
  [⟨3047, 3059, 512, 43, 10, 1, false⟩, ⟨3059, 3071, 512, 43, 11, 1, false⟩,
   ⟨3071, 3083, 512, 43, 11, 1, false⟩, ⟨3083, 3095, 512, 42, 11, 1, false⟩,
   ⟨3095, 3107, 512, 42, 13, 1, false⟩, ⟨3107, 3113, 512, 42, 11, 1, false⟩,
   ⟨3113, 3119, 512, 42, 11, 1, false⟩, ⟨3119, 3125, 512, 42, 12, 1, false⟩,
   ⟨3125, 3131, 512, 42, 12, 1, false⟩, ⟨3131, 3137, 512, 42, 13, 1, false⟩,
   ⟨3137, 3143, 512, 42, 13, 1, false⟩, ⟨3143, 3149, 512, 42, 13, 1, false⟩,
   ⟨3149, 3155, 512, 42, 13, 1, false⟩, ⟨3155, 3161, 512, 42, 12, 1, false⟩,
   ⟨3161, 3167, 512, 42, 11, 1, false⟩, ⟨3167, 3173, 512, 42, 11, 1, false⟩,
   ⟨3173, 3179, 512, 42, 11, 1, false⟩, ⟨3179, 3191, 512, 42, 13, 1, false⟩,
   ⟨3191, 3203, 512, 42, 11, 1, false⟩, ⟨3203, 3215, 512, 42, 11, 1, false⟩,
   ⟨3215, 3227, 512, 42, 10, 1, false⟩, ⟨3227, 3239, 512, 42, 10, 1, false⟩]
private theorem b5art5_00bbb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 4 48 1 3239 512 3047 512 b5art5_00bbb_od4_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od4_g0_21 <|
  checkOddSegFast_nil (by decide)

private theorem b5art5_00bbb_od4_g0 :
    OnRect 124332 124416 331955 332040 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5art5_00bbb_alpha 48 1 4
        3047 512 3239 512) :=
  b5art5_00bbb_gOddSeg 4 3047 512 (by decide) 3239 512 (by decide)
    b5art5_00bbb_od4_g0_boxes rfl b5art5_00bbb_od4_g0_ok

private theorem b5art5_00bbb_od5_g0_0 :
    b5art5_00bbb_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_1 :
    b5art5_00bbb_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_2 :
    b5art5_00bbb_odBoxOk 5
      ⟨201, 202, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_3 :
    b5art5_00bbb_odBoxOk 5
      ⟨404, 405, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_4 :
    b5art5_00bbb_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_5 :
    b5art5_00bbb_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_6 :
    b5art5_00bbb_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_7 :
    b5art5_00bbb_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_8 :
    b5art5_00bbb_odBoxOk 5
      ⟨409, 410, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_9 :
    b5art5_00bbb_odBoxOk 5
      ⟨410, 411, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_10 :
    b5art5_00bbb_odBoxOk 5
      ⟨411, 412, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_11 :
    b5art5_00bbb_odBoxOk 5
      ⟨206, 207, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_12 :
    b5art5_00bbb_odBoxOk 5
      ⟨207, 208, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_13 :
    b5art5_00bbb_odBoxOk 5
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_14 :
    b5art5_00bbb_odBoxOk 5
      ⟨417, 419, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_15 :
    b5art5_00bbb_odBoxOk 5
      ⟨419, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_16 :
    b5art5_00bbb_odBoxOk 5
      ⟨421, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_17 :
    b5art5_00bbb_odBoxOk 5
      ⟨423, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_18 :
    b5art5_00bbb_odBoxOk 5
      ⟨425, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_19 :
    b5art5_00bbb_odBoxOk 5
      ⟨427, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_20 :
    b5art5_00bbb_odBoxOk 5
      ⟨429, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_21 :
    b5art5_00bbb_odBoxOk 5
      ⟨431, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_22 :
    b5art5_00bbb_odBoxOk 5
      ⟨433, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_23 :
    b5art5_00bbb_odBoxOk 5
      ⟨435, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_24 :
    b5art5_00bbb_odBoxOk 5
      ⟨437, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_25 :
    b5art5_00bbb_odBoxOk 5
      ⟨439, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_26 :
    b5art5_00bbb_odBoxOk 5
      ⟨441, 443, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_27 :
    b5art5_00bbb_odBoxOk 5
      ⟨443, 444, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_28 :
    b5art5_00bbb_odBoxOk 5
      ⟨444, 445, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_29 :
    b5art5_00bbb_odBoxOk 5
      ⟨445, 446, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_30 :
    b5art5_00bbb_odBoxOk 5
      ⟨446, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_31 :
    b5art5_00bbb_odBoxOk 5
      ⟨447, 448, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_32 :
    b5art5_00bbb_odBoxOk 5
      ⟨448, 449, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_33 :
    b5art5_00bbb_odBoxOk 5
      ⟨449, 450, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_34 :
    b5art5_00bbb_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_35 :
    b5art5_00bbb_odBoxOk 5
      ⟨451, 452, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_36 :
    b5art5_00bbb_odBoxOk 5
      ⟨452, 453, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_37 :
    b5art5_00bbb_odBoxOk 5
      ⟨906, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_38 :
    b5art5_00bbb_odBoxOk 5
      ⟨907, 908, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_39 :
    b5art5_00bbb_odBoxOk 5
      ⟨908, 909, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_40 :
    b5art5_00bbb_odBoxOk 5
      ⟨909, 910, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_41 :
    b5art5_00bbb_odBoxOk 5
      ⟨910, 911, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_42 :
    b5art5_00bbb_odBoxOk 5
      ⟨911, 912, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_43 :
    b5art5_00bbb_odBoxOk 5
      ⟨912, 913, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_44 :
    b5art5_00bbb_odBoxOk 5
      ⟨913, 914, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_45 :
    b5art5_00bbb_odBoxOk 5
      ⟨914, 915, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_46 :
    b5art5_00bbb_odBoxOk 5
      ⟨915, 916, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_47 :
    b5art5_00bbb_odBoxOk 5
      ⟨916, 917, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_48 :
    b5art5_00bbb_odBoxOk 5
      ⟨917, 918, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_49 :
    b5art5_00bbb_odBoxOk 5
      ⟨918, 919, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_50 :
    b5art5_00bbb_odBoxOk 5
      ⟨919, 921, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_51 :
    b5art5_00bbb_odBoxOk 5
      ⟨921, 923, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_52 :
    b5art5_00bbb_odBoxOk 5
      ⟨923, 925, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_53 :
    b5art5_00bbb_odBoxOk 5
      ⟨925, 927, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_54 :
    b5art5_00bbb_odBoxOk 5
      ⟨927, 929, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_55 :
    b5art5_00bbb_odBoxOk 5
      ⟨929, 931, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_56 :
    b5art5_00bbb_odBoxOk 5
      ⟨931, 935, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_57 :
    b5art5_00bbb_odBoxOk 5
      ⟨935, 939, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_58 :
    b5art5_00bbb_odBoxOk 5
      ⟨1878, 1885, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od5_g0_59 :
    b5art5_00bbb_odBoxOk 5
      ⟨1885, 1892, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def b5art5_00bbb_od5_g0_boxes : List OddFastBox :=
  [⟨199, 200, 32, 42, 11, 1, true⟩, ⟨200, 201, 32, 42, 12, 1, true⟩,
   ⟨201, 202, 32, 42, 14, 1, true⟩, ⟨404, 405, 64, 42, 11, 1, true⟩,
   ⟨405, 406, 64, 42, 12, 1, true⟩, ⟨406, 407, 64, 42, 12, 1, true⟩,
   ⟨407, 408, 64, 42, 12, 1, true⟩, ⟨408, 409, 64, 42, 12, 1, true⟩,
   ⟨409, 410, 64, 42, 11, 1, true⟩, ⟨410, 411, 64, 42, 11, 1, true⟩,
   ⟨411, 412, 64, 42, 11, 1, true⟩, ⟨206, 207, 32, 42, 14, 1, true⟩,
   ⟨207, 208, 32, 42, 12, 1, true⟩, ⟨416, 417, 64, 42, 11, 1, false⟩,
   ⟨417, 419, 64, 42, 14, 1, false⟩, ⟨419, 421, 64, 42, 12, 1, false⟩,
   ⟨421, 423, 64, 42, 12, 1, false⟩, ⟨423, 425, 64, 42, 12, 1, false⟩,
   ⟨425, 427, 64, 42, 12, 1, false⟩, ⟨427, 429, 64, 42, 11, 1, false⟩,
   ⟨429, 431, 64, 42, 11, 1, false⟩, ⟨431, 433, 64, 42, 11, 1, false⟩,
   ⟨433, 435, 64, 42, 12, 1, false⟩, ⟨435, 437, 64, 42, 12, 1, false⟩,
   ⟨437, 439, 64, 42, 12, 1, false⟩, ⟨439, 441, 64, 42, 12, 1, false⟩,
   ⟨441, 443, 64, 42, 13, 1, false⟩, ⟨443, 444, 64, 42, 11, 1, false⟩,
   ⟨444, 445, 64, 42, 11, 1, false⟩, ⟨445, 446, 64, 42, 11, 1, false⟩,
   ⟨446, 447, 64, 42, 11, 1, false⟩, ⟨447, 448, 64, 42, 12, 1, false⟩,
   ⟨448, 449, 64, 41, 12, 1, false⟩, ⟨449, 450, 64, 41, 12, 1, false⟩,
   ⟨450, 451, 64, 41, 12, 1, false⟩, ⟨451, 452, 64, 41, 13, 1, false⟩,
   ⟨452, 453, 64, 41, 14, 1, false⟩, ⟨906, 907, 128, 41, 12, 1, false⟩,
   ⟨907, 908, 128, 41, 12, 1, false⟩, ⟨908, 909, 128, 41, 12, 1, false⟩,
   ⟨909, 910, 128, 41, 13, 1, false⟩, ⟨910, 911, 128, 41, 13, 1, false⟩,
   ⟨911, 912, 128, 41, 13, 1, false⟩, ⟨912, 913, 128, 41, 13, 1, false⟩,
   ⟨913, 914, 128, 41, 13, 1, false⟩, ⟨914, 915, 128, 41, 13, 1, false⟩,
   ⟨915, 916, 128, 41, 13, 1, false⟩, ⟨916, 917, 128, 41, 13, 1, false⟩,
   ⟨917, 918, 128, 41, 12, 1, false⟩, ⟨918, 919, 128, 41, 12, 1, false⟩,
   ⟨919, 921, 128, 41, 14, 1, false⟩, ⟨921, 923, 128, 41, 12, 1, false⟩,
   ⟨923, 925, 128, 41, 12, 1, false⟩, ⟨925, 927, 128, 41, 12, 1, false⟩,
   ⟨927, 929, 128, 41, 11, 1, false⟩, ⟨929, 931, 128, 41, 11, 1, false⟩,
   ⟨931, 935, 128, 41, 13, 1, false⟩, ⟨935, 939, 128, 41, 12, 1, false⟩,
   ⟨1878, 1885, 256, 41, 10, 1, false⟩, ⟨1885, 1892, 256, 41, 10, 1, false⟩]
private theorem b5art5_00bbb_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 5 48 1 1892 256 199 32 b5art5_00bbb_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od5_g0_59 <|
  checkOddSegFast_nil (by decide)

private theorem b5art5_00bbb_od5_g0 :
    OnRect 124332 124416 331955 332040 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5art5_00bbb_alpha 48 1 5
        199 32 1892 256) :=
  b5art5_00bbb_gOddSeg 5 199 32 (by decide) 1892 256 (by decide)
    b5art5_00bbb_od5_g0_boxes rfl b5art5_00bbb_od5_g0_ok

private theorem b5art5_00bbb_od6_g0_0 :
    b5art5_00bbb_odBoxOk 6
      ⟨7685, 7704, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_1 :
    b5art5_00bbb_odBoxOk 6
      ⟨7704, 7723, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_2 :
    b5art5_00bbb_odBoxOk 6
      ⟨7723, 7742, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_3 :
    b5art5_00bbb_odBoxOk 6
      ⟨7742, 7761, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_4 :
    b5art5_00bbb_odBoxOk 6
      ⟨15522, 15541, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_5 :
    b5art5_00bbb_odBoxOk 6
      ⟨15541, 15560, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_6 :
    b5art5_00bbb_odBoxOk 6
      ⟨15560, 15579, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_7 :
    b5art5_00bbb_odBoxOk 6
      ⟨15579, 15598, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_8 :
    b5art5_00bbb_odBoxOk 6
      ⟨15598, 15617, 2048, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_9 :
    b5art5_00bbb_odBoxOk 6
      ⟨31234, 31253, 4096, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_10 :
    b5art5_00bbb_odBoxOk 6
      ⟨31253, 31272, 4096, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_11 :
    b5art5_00bbb_odBoxOk 6
      ⟨31272, 31291, 4096, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_12 :
    b5art5_00bbb_odBoxOk 6
      ⟨31291, 31310, 4096, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_13 :
    b5art5_00bbb_odBoxOk 6
      ⟨31310, 31329, 4096, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_14 :
    b5art5_00bbb_odBoxOk 6
      ⟨31329, 31348, 4096, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_15 :
    b5art5_00bbb_odBoxOk 6
      ⟨31348, 31367, 4096, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_16 :
    b5art5_00bbb_odBoxOk 6
      ⟨31367, 31386, 4096, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_17 :
    b5art5_00bbb_odBoxOk 6
      ⟨31386, 31405, 4096, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_18 :
    b5art5_00bbb_odBoxOk 6
      ⟨31405, 31443, 4096, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_19 :
    b5art5_00bbb_odBoxOk 6
      ⟨31443, 31481, 4096, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_20 :
    b5art5_00bbb_odBoxOk 6
      ⟨31481, 31519, 4096, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_21 :
    b5art5_00bbb_odBoxOk 6
      ⟨31519, 31557, 4096, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_22 :
    b5art5_00bbb_odBoxOk 6
      ⟨31557, 31595, 4096, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_23 :
    b5art5_00bbb_odBoxOk 6
      ⟨31595, 31671, 4096, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_24 :
    b5art5_00bbb_odBoxOk 6
      ⟨31671, 31747, 4096, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_25 :
    b5art5_00bbb_odBoxOk 6
      ⟨31747, 31823, 4096, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_26 :
    b5art5_00bbb_odBoxOk 6
      ⟨63646, 63779, 8192, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_g0_27 :
    b5art5_00bbb_odBoxOk 6
      ⟨63779, 63912, 8192, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def b5art5_00bbb_od6_g0_boxes : List OddFastBox :=
  [⟨7685, 7704, 1024, 41, 11, 1, false⟩, ⟨7704, 7723, 1024, 41, 11, 1, false⟩,
   ⟨7723, 7742, 1024, 41, 12, 1, false⟩, ⟨7742, 7761, 1024, 41, 13, 1, false⟩,
   ⟨15522, 15541, 2048, 41, 11, 1, false⟩, ⟨15541, 15560, 2048, 41, 11, 1, false⟩,
   ⟨15560, 15579, 2048, 41, 12, 1, false⟩, ⟨15579, 15598, 2048, 41, 13, 1, false⟩,
   ⟨15598, 15617, 2048, 41, 15, 1, false⟩, ⟨31234, 31253, 4096, 47, 13, 1, false⟩,
   ⟨31253, 31272, 4096, 47, 13, 1, false⟩, ⟨31272, 31291, 4096, 47, 14, 1, false⟩,
   ⟨31291, 31310, 4096, 47, 14, 1, false⟩, ⟨31310, 31329, 4096, 47, 14, 1, false⟩,
   ⟨31329, 31348, 4096, 47, 14, 1, false⟩, ⟨31348, 31367, 4096, 47, 13, 1, false⟩,
   ⟨31367, 31386, 4096, 47, 13, 1, false⟩, ⟨31386, 31405, 4096, 47, 13, 1, false⟩,
   ⟨31405, 31443, 4096, 41, 14, 1, false⟩, ⟨31443, 31481, 4096, 41, 13, 1, false⟩,
   ⟨31481, 31519, 4096, 41, 12, 1, false⟩, ⟨31519, 31557, 4096, 41, 11, 1, false⟩,
   ⟨31557, 31595, 4096, 41, 11, 1, false⟩, ⟨31595, 31671, 4096, 41, 13, 1, false⟩,
   ⟨31671, 31747, 4096, 41, 11, 1, false⟩, ⟨31747, 31823, 4096, 41, 11, 1, false⟩,
   ⟨63646, 63779, 8192, 41, 10, 1, false⟩, ⟨63779, 63912, 8192, 41, 10, 1, false⟩]
private theorem b5art5_00bbb_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 6 48 1 63912 8192 7685 1024 b5art5_00bbb_od6_g0_boxes =
          true :=
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od6_g0_27 <|
  checkOddSegFast_nil (by decide)

private theorem b5art5_00bbb_od6_g0 :
    OnRect 124332 124416 331955 332040 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5art5_00bbb_alpha 48 1 6
        7685 1024 63912 8192) :=
  b5art5_00bbb_gOddSeg 6 7685 1024 (by decide) 63912 8192 (by decide)
    b5art5_00bbb_od6_g0_boxes rfl b5art5_00bbb_od6_g0_ok

private theorem b5art5_00bbb_od7_g0_0 :
    b5art5_00bbb_odBoxOk 7
      ⟨8856, 8875, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od7_g0_1 :
    b5art5_00bbb_odBoxOk 7
      ⟨8875, 8894, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od7_g0_2 :
    b5art5_00bbb_odBoxOk 7
      ⟨8894, 8913, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od7_g0_3 :
    b5art5_00bbb_odBoxOk 7
      ⟨8913, 8932, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od7_g0_4 :
    b5art5_00bbb_odBoxOk 7
      ⟨8932, 8951, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od7_g0_5 :
    b5art5_00bbb_odBoxOk 7
      ⟨8951, 8970, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od7_g0_6 :
    b5art5_00bbb_odBoxOk 7
      ⟨8970, 8989, 1024, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od7_g0_7 :
    b5art5_00bbb_odBoxOk 7
      ⟨17978, 17997, 2048, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od7_g0_8 :
    b5art5_00bbb_odBoxOk 7
      ⟨17997, 18016, 2048, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od7_g0_9 :
    b5art5_00bbb_odBoxOk 7
      ⟨18016, 18035, 2048, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od7_g0_10 :
    b5art5_00bbb_odBoxOk 7
      ⟨18035, 18054, 2048, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od7_g0_11 :
    b5art5_00bbb_odBoxOk 7
      ⟨18054, 18073, 2048, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od7_g0_12 :
    b5art5_00bbb_odBoxOk 7
      ⟨18073, 18092, 2048, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od7_g0_13 :
    b5art5_00bbb_odBoxOk 7
      ⟨9046, 9065, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od7_g0_14 :
    b5art5_00bbb_odBoxOk 7
      ⟨9065, 9084, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od7_g0_15 :
    b5art5_00bbb_odBoxOk 7
      ⟨9084, 9103, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od7_g0_16 :
    b5art5_00bbb_odBoxOk 7
      ⟨9103, 9122, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od7_g0_17 :
    b5art5_00bbb_odBoxOk 7
      ⟨9122, 9141, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od7_g0_18 :
    b5art5_00bbb_odBoxOk 7
      ⟨9141, 9160, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private def b5art5_00bbb_od7_g0_boxes : List OddFastBox :=
  [⟨8856, 8875, 1024, 40, 10, 1, false⟩, ⟨8875, 8894, 1024, 40, 10, 1, false⟩,
   ⟨8894, 8913, 1024, 40, 11, 1, false⟩, ⟨8913, 8932, 1024, 40, 11, 1, false⟩,
   ⟨8932, 8951, 1024, 40, 12, 1, false⟩, ⟨8951, 8970, 1024, 40, 12, 1, false⟩,
   ⟨8970, 8989, 1024, 40, 15, 1, false⟩, ⟨17978, 17997, 2048, 40, 12, 1, false⟩,
   ⟨17997, 18016, 2048, 40, 12, 1, false⟩, ⟨18016, 18035, 2048, 40, 12, 1, false⟩,
   ⟨18035, 18054, 2048, 40, 12, 1, false⟩, ⟨18054, 18073, 2048, 40, 12, 1, false⟩,
   ⟨18073, 18092, 2048, 40, 12, 1, false⟩, ⟨9046, 9065, 1024, 40, 14, 1, false⟩,
   ⟨9065, 9084, 1024, 40, 12, 1, false⟩, ⟨9084, 9103, 1024, 40, 12, 1, false⟩,
   ⟨9103, 9122, 1024, 40, 11, 1, false⟩, ⟨9122, 9141, 1024, 40, 10, 1, false⟩,
   ⟨9141, 9160, 1024, 40, 10, 1, false⟩]
private theorem b5art5_00bbb_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 7 48 1 9160 1024 8856 1024 b5art5_00bbb_od7_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od7_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od7_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od7_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od7_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od7_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od7_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od7_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od7_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od7_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od7_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od7_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od7_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od7_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od7_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od7_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od7_g0_18 <|
  checkOddSegFast_nil (by decide)

private theorem b5art5_00bbb_od7_g0 :
    OnRect 124332 124416 331955 332040 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5art5_00bbb_alpha 48 1 7
        8856 1024 9160 1024) :=
  b5art5_00bbb_gOddSeg 7 8856 1024 (by decide) 9160 1024 (by decide)
    b5art5_00bbb_od7_g0_boxes rfl b5art5_00bbb_od7_g0_ok

private theorem b5art5_00bbb_od8_g0_0 :
    b5art5_00bbb_odBoxOk 8
      ⟨2598, 2603, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_g0_1 :
    b5art5_00bbb_odBoxOk 8
      ⟨5206, 5211, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_g0_2 :
    b5art5_00bbb_odBoxOk 8
      ⟨5211, 5216, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_g0_3 :
    b5art5_00bbb_odBoxOk 8
      ⟨5216, 5221, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_g0_4 :
    b5art5_00bbb_odBoxOk 8
      ⟨5221, 5226, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_g0_5 :
    b5art5_00bbb_odBoxOk 8
      ⟨5226, 5231, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_g0_6 :
    b5art5_00bbb_odBoxOk 8
      ⟨5231, 5236, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_g0_7 :
    b5art5_00bbb_odBoxOk 8
      ⟨5236, 5241, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_g0_8 :
    b5art5_00bbb_odBoxOk 8
      ⟨5241, 5246, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_g0_9 :
    b5art5_00bbb_odBoxOk 8
      ⟨5246, 5251, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_g0_10 :
    b5art5_00bbb_odBoxOk 8
      ⟨5251, 5256, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_g0_11 :
    b5art5_00bbb_odBoxOk 8
      ⟨5256, 5261, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_g0_12 :
    b5art5_00bbb_odBoxOk 8
      ⟨5261, 5271, 512, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_g0_13 :
    b5art5_00bbb_odBoxOk 8
      ⟨5271, 5276, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private def b5art5_00bbb_od8_g0_boxes : List OddFastBox :=
  [⟨2598, 2603, 256, 38, 11, 1, false⟩, ⟨5206, 5211, 512, 38, 10, 1, false⟩,
   ⟨5211, 5216, 512, 38, 10, 1, false⟩, ⟨5216, 5221, 512, 38, 11, 1, false⟩,
   ⟨5221, 5226, 512, 38, 11, 1, false⟩, ⟨5226, 5231, 512, 38, 11, 1, false⟩,
   ⟨5231, 5236, 512, 38, 11, 1, false⟩, ⟨5236, 5241, 512, 38, 11, 1, false⟩,
   ⟨5241, 5246, 512, 38, 11, 1, false⟩, ⟨5246, 5251, 512, 38, 11, 1, false⟩,
   ⟨5251, 5256, 512, 38, 11, 1, false⟩, ⟨5256, 5261, 512, 38, 10, 1, false⟩,
   ⟨5261, 5271, 512, 38, 13, 1, false⟩, ⟨5271, 5276, 512, 38, 9, 1, false⟩]
private theorem b5art5_00bbb_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 8 48 1 5276 512 2598 256 b5art5_00bbb_od8_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od8_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od8_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od8_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od8_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od8_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od8_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od8_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od8_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od8_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od8_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5art5_00bbb_od8_g0_13 <|
  checkOddSegFast_nil (by decide)

private theorem b5art5_00bbb_od8_g0 :
    OnRect 124332 124416 331955 332040 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5art5_00bbb_alpha 48 1 8
        2598 256 5276 512) :=
  b5art5_00bbb_gOddSeg 8 2598 256 (by decide) 5276 512 (by decide)
    b5art5_00bbb_od8_g0_boxes rfl b5art5_00bbb_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
