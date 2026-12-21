/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0406bCore

/-!
# Tile-level gap boxes for `m9t04_06b` (windows the parent `pcp006` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t04_06b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t04_06b_m11 m9t04_06b_m12 m9t04_06b_m22
      m9t04_06b_m11Col m9t04_06b_m12Col m9t04_06b_m22Col
      m9t04_06b_hsI m9t04_06b_hσI m9t04_06b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1033 1034 2782 2783 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t04_06b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t04_06b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t04_06b_m11 m9t04_06b_m12 m9t04_06b_m22
    m9t04_06b_m11Col m9t04_06b_m12Col m9t04_06b_m22Col
    (by decide) (by decide) (by decide) m9t04_06b_mat_ok
    m9t04_06b_m11Col_ok m9t04_06b_m12Col_ok m9t04_06b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t04_06b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t04_06b_pPos m9t04_06b_pNeg
      m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1033 1034 2782 2783 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_06b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t04_06b_δ0I.Mem s35_scale
      (((2782 + 2783 - (1033 + 1034) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t04_06b_hδI.Mem s35_scale
      (((2783 - 2782 + (1034 - 1033) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t04_06b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t04_06b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t04_06b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t04_06b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t04_06b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t04_06b_psi_ok
    m9t04_06b_pPosCol_ok m9t04_06b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t04_06b_ev2_g0_0 :
    m9t04_06b_evBoxOk 2
      ⟨384, 385, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t04_06b_ev2_g0_1 :
    m9t04_06b_evBoxOk 2
      ⟨385, 386, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private def m9t04_06b_ev2_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 8, 1⟩, ⟨385, 386, 128, 23, 7, 1⟩]
private theorem m9t04_06b_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9t04_06b_m11 m9t04_06b_m12 m9t04_06b_m22
      m9t04_06b_m11Col m9t04_06b_m12Col m9t04_06b_m22Col
      m9t04_06b_hsI m9t04_06b_hσI m9t04_06b_heI
      2 48 1 386 128 384 128 m9t04_06b_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9t04_06b_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t04_06b_ev2_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m9t04_06b_ev2_g0 :
    OnRect 1033 1034 2782 2783 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t04_06b_alpha 48 1 2
        384 128 386 128) :=
  m9t04_06b_gEvenSeg 2 384 128 (by decide) 386 128 (by decide)
    m9t04_06b_ev2_g0_boxes rfl m9t04_06b_ev2_g0_ok

private theorem m9t04_06b_ev4_g0_0 :
    m9t04_06b_evBoxOk 4
      ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t04_06b_ev4_g0_1 :
    m9t04_06b_evBoxOk 4
      ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_06b_ev4_g0_2 :
    m9t04_06b_evBoxOk 4
      ⟨1283, 1284, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private def m9t04_06b_ev4_g0_boxes : List EvenFastBox :=
  [⟨1280, 1281, 256, 26, 7, 1⟩, ⟨1281, 1283, 256, 22, 6, 1⟩, ⟨1283, 1284, 256, 26, 6, 1⟩]
private theorem m9t04_06b_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9t04_06b_m11 m9t04_06b_m12 m9t04_06b_m22
      m9t04_06b_m11Col m9t04_06b_m12Col m9t04_06b_m22Col
      m9t04_06b_hsI m9t04_06b_hσI m9t04_06b_heI
      4 48 1 1284 256 1280 256 m9t04_06b_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9t04_06b_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t04_06b_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t04_06b_ev4_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m9t04_06b_ev4_g0 :
    OnRect 1033 1034 2782 2783 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t04_06b_alpha 48 1 4
        1280 256 1284 256) :=
  m9t04_06b_gEvenSeg 4 1280 256 (by decide) 1284 256 (by decide)
    m9t04_06b_ev4_g0_boxes rfl m9t04_06b_ev4_g0_ok

private theorem m9t04_06b_od0_g0_0 :
    m9t04_06b_odBoxOk 0
      ⟨6815, 6825, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od0_g0_1 :
    m9t04_06b_odBoxOk 0
      ⟨6825, 6835, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od0_g0_2 :
    m9t04_06b_odBoxOk 0
      ⟨6835, 6845, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od0_g0_3 :
    m9t04_06b_odBoxOk 0
      ⟨6845, 6855, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od0_g0_4 :
    m9t04_06b_odBoxOk 0
      ⟨6855, 6865, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od0_g0_5 :
    m9t04_06b_odBoxOk 0
      ⟨6865, 6875, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od0_g0_6 :
    m9t04_06b_odBoxOk 0
      ⟨6875, 6885, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od0_g0_7 :
    m9t04_06b_odBoxOk 0
      ⟨6885, 6895, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04_06b_od0_g0_boxes : List OddFastBox :=
  [⟨6815, 6825, 1024, 42, 12, 1, false⟩, ⟨6825, 6835, 1024, 42, 13, 1, false⟩,
   ⟨6835, 6845, 1024, 42, 13, 1, false⟩, ⟨6845, 6855, 1024, 42, 13, 1, false⟩,
   ⟨6855, 6865, 1024, 42, 13, 1, false⟩, ⟨6865, 6875, 1024, 42, 13, 1, false⟩,
   ⟨6875, 6885, 1024, 42, 13, 1, false⟩, ⟨6885, 6895, 1024, 42, 12, 1, false⟩]
private theorem m9t04_06b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 0 48 1 6895 1024 6815 1024 m9t04_06b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od0_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od0_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od0_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od0_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od0_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_06b_od0_g0 :
    OnRect 1033 1034 2782 2783 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_06b_alpha 48 1 0
        6815 1024 6895 1024) :=
  m9t04_06b_gOddSeg 0 6815 1024 (by decide) 6895 1024 (by decide)
    m9t04_06b_od0_g0_boxes rfl m9t04_06b_od0_g0_ok

private theorem m9t04_06b_od2_g0_0 :
    m9t04_06b_odBoxOk 2
      ⟨4024, 4037, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_1 :
    m9t04_06b_odBoxOk 2
      ⟨4037, 4050, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_2 :
    m9t04_06b_odBoxOk 2
      ⟨4050, 4063, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_3 :
    m9t04_06b_odBoxOk 2
      ⟨4063, 4076, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_4 :
    m9t04_06b_odBoxOk 2
      ⟨4076, 4089, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_5 :
    m9t04_06b_odBoxOk 2
      ⟨4089, 4102, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_6 :
    m9t04_06b_odBoxOk 2
      ⟨4102, 4115, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_7 :
    m9t04_06b_odBoxOk 2
      ⟨4115, 4128, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_8 :
    m9t04_06b_odBoxOk 2
      ⟨4128, 4141, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_9 :
    m9t04_06b_odBoxOk 2
      ⟨4141, 4154, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_10 :
    m9t04_06b_odBoxOk 2
      ⟨4154, 4167, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_11 :
    m9t04_06b_odBoxOk 2
      ⟨4167, 4180, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_12 :
    m9t04_06b_odBoxOk 2
      ⟨4180, 4193, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_13 :
    m9t04_06b_odBoxOk 2
      ⟨4193, 4206, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_14 :
    m9t04_06b_odBoxOk 2
      ⟨4206, 4219, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_15 :
    m9t04_06b_odBoxOk 2
      ⟨4219, 4232, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_16 :
    m9t04_06b_odBoxOk 2
      ⟨4232, 4245, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_17 :
    m9t04_06b_odBoxOk 2
      ⟨4245, 4258, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_18 :
    m9t04_06b_odBoxOk 2
      ⟨4258, 4271, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_19 :
    m9t04_06b_odBoxOk 2
      ⟨4271, 4284, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_20 :
    m9t04_06b_odBoxOk 2
      ⟨4284, 4297, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_21 :
    m9t04_06b_odBoxOk 2
      ⟨4297, 4310, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_22 :
    m9t04_06b_odBoxOk 2
      ⟨4310, 4323, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_23 :
    m9t04_06b_odBoxOk 2
      ⟨4323, 4336, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_24 :
    m9t04_06b_odBoxOk 2
      ⟨4336, 4349, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_25 :
    m9t04_06b_odBoxOk 2
      ⟨4349, 4362, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_26 :
    m9t04_06b_odBoxOk 2
      ⟨4362, 4375, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_27 :
    m9t04_06b_odBoxOk 2
      ⟨4375, 4388, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_28 :
    m9t04_06b_odBoxOk 2
      ⟨4388, 4401, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_29 :
    m9t04_06b_odBoxOk 2
      ⟨4401, 4414, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_30 :
    m9t04_06b_odBoxOk 2
      ⟨4414, 4427, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g0_31 :
    m9t04_06b_odBoxOk 2
      ⟨4427, 4440, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t04_06b_od2_g0_boxes : List OddFastBox :=
  [⟨4024, 4037, 1024, 45, 13, 1, false⟩, ⟨4037, 4050, 1024, 45, 13, 1, false⟩,
   ⟨4050, 4063, 1024, 45, 13, 1, false⟩, ⟨4063, 4076, 1024, 45, 13, 1, false⟩,
   ⟨4076, 4089, 1024, 45, 13, 1, false⟩, ⟨4089, 4102, 1024, 45, 14, 1, false⟩,
   ⟨4102, 4115, 1024, 44, 14, 1, false⟩, ⟨4115, 4128, 1024, 44, 15, 1, false⟩,
   ⟨4128, 4141, 1024, 44, 15, 1, false⟩, ⟨4141, 4154, 1024, 44, 15, 1, false⟩,
   ⟨4154, 4167, 1024, 44, 15, 1, false⟩, ⟨4167, 4180, 1024, 44, 15, 1, false⟩,
   ⟨4180, 4193, 1024, 44, 15, 1, false⟩, ⟨4193, 4206, 1024, 44, 15, 1, false⟩,
   ⟨4206, 4219, 1024, 44, 15, 1, false⟩, ⟨4219, 4232, 1024, 44, 15, 1, false⟩,
   ⟨4232, 4245, 1024, 44, 15, 1, false⟩, ⟨4245, 4258, 1024, 44, 14, 1, false⟩,
   ⟨4258, 4271, 1024, 44, 14, 1, false⟩, ⟨4271, 4284, 1024, 44, 14, 1, false⟩,
   ⟨4284, 4297, 1024, 44, 13, 1, false⟩, ⟨4297, 4310, 1024, 44, 13, 1, false⟩,
   ⟨4310, 4323, 1024, 44, 13, 1, false⟩, ⟨4323, 4336, 1024, 44, 13, 1, false⟩,
   ⟨4336, 4349, 1024, 44, 13, 1, false⟩, ⟨4349, 4362, 1024, 44, 13, 1, false⟩,
   ⟨4362, 4375, 1024, 44, 13, 1, false⟩, ⟨4375, 4388, 1024, 44, 13, 1, false⟩,
   ⟨4388, 4401, 1024, 44, 13, 1, false⟩, ⟨4401, 4414, 1024, 44, 13, 1, false⟩,
   ⟨4414, 4427, 1024, 44, 13, 1, false⟩, ⟨4427, 4440, 1024, 44, 13, 1, false⟩]
private theorem m9t04_06b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 2 48 1 4440 1024 4024 1024 m9t04_06b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g0_31 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_06b_od2_g0 :
    OnRect 1033 1034 2782 2783 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_06b_alpha 48 1 2
        4024 1024 4440 1024) :=
  m9t04_06b_gOddSeg 2 4024 1024 (by decide) 4440 1024 (by decide)
    m9t04_06b_od2_g0_boxes rfl m9t04_06b_od2_g0_ok

private theorem m9t04_06b_od2_g1_0 :
    m9t04_06b_odBoxOk 2
      ⟨5314, 5329, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_1 :
    m9t04_06b_odBoxOk 2
      ⟨5329, 5344, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_2 :
    m9t04_06b_odBoxOk 2
      ⟨5344, 5359, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_3 :
    m9t04_06b_odBoxOk 2
      ⟨5359, 5374, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_4 :
    m9t04_06b_odBoxOk 2
      ⟨5374, 5389, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_5 :
    m9t04_06b_odBoxOk 2
      ⟨5389, 5404, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_6 :
    m9t04_06b_odBoxOk 2
      ⟨5404, 5419, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_7 :
    m9t04_06b_odBoxOk 2
      ⟨5419, 5434, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_8 :
    m9t04_06b_odBoxOk 2
      ⟨5434, 5449, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_9 :
    m9t04_06b_odBoxOk 2
      ⟨5449, 5464, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_10 :
    m9t04_06b_odBoxOk 2
      ⟨5464, 5479, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_11 :
    m9t04_06b_odBoxOk 2
      ⟨5479, 5494, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_12 :
    m9t04_06b_odBoxOk 2
      ⟨5494, 5509, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_13 :
    m9t04_06b_odBoxOk 2
      ⟨5509, 5524, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_14 :
    m9t04_06b_odBoxOk 2
      ⟨5524, 5539, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_15 :
    m9t04_06b_odBoxOk 2
      ⟨5539, 5554, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_16 :
    m9t04_06b_odBoxOk 2
      ⟨5554, 5569, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_17 :
    m9t04_06b_odBoxOk 2
      ⟨5569, 5584, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_18 :
    m9t04_06b_odBoxOk 2
      ⟨5584, 5599, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_19 :
    m9t04_06b_odBoxOk 2
      ⟨5599, 5614, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_20 :
    m9t04_06b_odBoxOk 2
      ⟨5614, 5629, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_21 :
    m9t04_06b_odBoxOk 2
      ⟨5629, 5644, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_22 :
    m9t04_06b_odBoxOk 2
      ⟨5644, 5659, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_23 :
    m9t04_06b_odBoxOk 2
      ⟨5659, 5674, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_24 :
    m9t04_06b_odBoxOk 2
      ⟨5674, 5689, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_25 :
    m9t04_06b_odBoxOk 2
      ⟨5689, 5704, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_26 :
    m9t04_06b_odBoxOk 2
      ⟨5704, 5719, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_27 :
    m9t04_06b_odBoxOk 2
      ⟨5719, 5734, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_28 :
    m9t04_06b_odBoxOk 2
      ⟨5734, 5749, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_29 :
    m9t04_06b_odBoxOk 2
      ⟨5749, 5764, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_30 :
    m9t04_06b_odBoxOk 2
      ⟨5764, 5779, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od2_g1_31 :
    m9t04_06b_odBoxOk 2
      ⟨5779, 5794, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t04_06b_od2_g1_boxes : List OddFastBox :=
  [⟨5314, 5329, 1024, 43, 13, 1, false⟩, ⟨5329, 5344, 1024, 43, 13, 1, false⟩,
   ⟨5344, 5359, 1024, 43, 13, 1, false⟩, ⟨5359, 5374, 1024, 43, 13, 1, false⟩,
   ⟨5374, 5389, 1024, 43, 13, 1, false⟩, ⟨5389, 5404, 1024, 43, 13, 1, false⟩,
   ⟨5404, 5419, 1024, 43, 13, 1, false⟩, ⟨5419, 5434, 1024, 43, 13, 1, false⟩,
   ⟨5434, 5449, 1024, 43, 13, 1, false⟩, ⟨5449, 5464, 1024, 43, 13, 1, false⟩,
   ⟨5464, 5479, 1024, 43, 13, 1, false⟩, ⟨5479, 5494, 1024, 43, 13, 1, false⟩,
   ⟨5494, 5509, 1024, 43, 13, 1, false⟩, ⟨5509, 5524, 1024, 43, 13, 1, false⟩,
   ⟨5524, 5539, 1024, 43, 13, 1, false⟩, ⟨5539, 5554, 1024, 43, 13, 1, false⟩,
   ⟨5554, 5569, 1024, 43, 13, 1, false⟩, ⟨5569, 5584, 1024, 43, 13, 1, false⟩,
   ⟨5584, 5599, 1024, 43, 13, 1, false⟩, ⟨5599, 5614, 1024, 43, 13, 1, false⟩,
   ⟨5614, 5629, 1024, 43, 13, 1, false⟩, ⟨5629, 5644, 1024, 43, 13, 1, false⟩,
   ⟨5644, 5659, 1024, 43, 13, 1, false⟩, ⟨5659, 5674, 1024, 43, 13, 1, false⟩,
   ⟨5674, 5689, 1024, 43, 13, 1, false⟩, ⟨5689, 5704, 1024, 43, 13, 1, false⟩,
   ⟨5704, 5719, 1024, 43, 13, 1, false⟩, ⟨5719, 5734, 1024, 43, 13, 1, false⟩,
   ⟨5734, 5749, 1024, 43, 13, 1, false⟩, ⟨5749, 5764, 1024, 43, 13, 1, false⟩,
   ⟨5764, 5779, 1024, 43, 13, 1, false⟩, ⟨5779, 5794, 1024, 43, 13, 1, false⟩]
private theorem m9t04_06b_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 2 48 1 5794 1024 5314 1024 m9t04_06b_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od2_g1_31 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_06b_od2_g1 :
    OnRect 1033 1034 2782 2783 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_06b_alpha 48 1 2
        5314 1024 5794 1024) :=
  m9t04_06b_gOddSeg 2 5314 1024 (by decide) 5794 1024 (by decide)
    m9t04_06b_od2_g1_boxes rfl m9t04_06b_od2_g1_ok

private theorem m9t04_06b_od3_g0_0 :
    m9t04_06b_odBoxOk 3
      ⟨9222, 9239, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_1 :
    m9t04_06b_odBoxOk 3
      ⟨9239, 9256, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_2 :
    m9t04_06b_odBoxOk 3
      ⟨9256, 9273, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_3 :
    m9t04_06b_odBoxOk 3
      ⟨9273, 9290, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_4 :
    m9t04_06b_odBoxOk 3
      ⟨9290, 9307, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_5 :
    m9t04_06b_odBoxOk 3
      ⟨9307, 9324, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_6 :
    m9t04_06b_odBoxOk 3
      ⟨9324, 9341, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_7 :
    m9t04_06b_odBoxOk 3
      ⟨9341, 9358, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_8 :
    m9t04_06b_odBoxOk 3
      ⟨9358, 9375, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_9 :
    m9t04_06b_odBoxOk 3
      ⟨9375, 9392, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_10 :
    m9t04_06b_odBoxOk 3
      ⟨18784, 18801, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_11 :
    m9t04_06b_odBoxOk 3
      ⟨18801, 18818, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_12 :
    m9t04_06b_odBoxOk 3
      ⟨18818, 18835, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_13 :
    m9t04_06b_odBoxOk 3
      ⟨18835, 18852, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_14 :
    m9t04_06b_odBoxOk 3
      ⟨18852, 18869, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_15 :
    m9t04_06b_odBoxOk 3
      ⟨18869, 18886, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_16 :
    m9t04_06b_odBoxOk 3
      ⟨18886, 18903, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_17 :
    m9t04_06b_odBoxOk 3
      ⟨18903, 18920, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_18 :
    m9t04_06b_odBoxOk 3
      ⟨18920, 18937, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_19 :
    m9t04_06b_odBoxOk 3
      ⟨18937, 18954, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_20 :
    m9t04_06b_odBoxOk 3
      ⟨18954, 18971, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_21 :
    m9t04_06b_odBoxOk 3
      ⟨18971, 18988, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_22 :
    m9t04_06b_odBoxOk 3
      ⟨18988, 19005, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_23 :
    m9t04_06b_odBoxOk 3
      ⟨19005, 19022, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_24 :
    m9t04_06b_odBoxOk 3
      ⟨19022, 19039, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_25 :
    m9t04_06b_odBoxOk 3
      ⟨19039, 19056, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_26 :
    m9t04_06b_odBoxOk 3
      ⟨19056, 19073, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_27 :
    m9t04_06b_odBoxOk 3
      ⟨19073, 19090, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_28 :
    m9t04_06b_odBoxOk 3
      ⟨19090, 19107, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_29 :
    m9t04_06b_odBoxOk 3
      ⟨19107, 19124, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_30 :
    m9t04_06b_odBoxOk 3
      ⟨9562, 9579, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_31 :
    m9t04_06b_odBoxOk 3
      ⟨9579, 9596, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_32 :
    m9t04_06b_odBoxOk 3
      ⟨9596, 9613, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_33 :
    m9t04_06b_odBoxOk 3
      ⟨9613, 9630, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_34 :
    m9t04_06b_odBoxOk 3
      ⟨9630, 9647, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_35 :
    m9t04_06b_odBoxOk 3
      ⟨9647, 9664, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_36 :
    m9t04_06b_odBoxOk 3
      ⟨9664, 9681, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_37 :
    m9t04_06b_odBoxOk 3
      ⟨9681, 9698, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_38 :
    m9t04_06b_odBoxOk 3
      ⟨9698, 9715, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_39 :
    m9t04_06b_odBoxOk 3
      ⟨9715, 9749, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g0_40 :
    m9t04_06b_odBoxOk 3
      ⟨9749, 9766, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04_06b_od3_g0_boxes : List OddFastBox :=
  [⟨9222, 9239, 2048, 44, 13, 1, false⟩, ⟨9239, 9256, 2048, 44, 13, 1, false⟩,
   ⟨9256, 9273, 2048, 44, 14, 1, false⟩, ⟨9273, 9290, 2048, 44, 14, 1, false⟩,
   ⟨9290, 9307, 2048, 44, 14, 1, false⟩, ⟨9307, 9324, 2048, 44, 14, 1, false⟩,
   ⟨9324, 9341, 2048, 44, 14, 1, false⟩, ⟨9341, 9358, 2048, 44, 15, 1, false⟩,
   ⟨9358, 9375, 2048, 44, 15, 1, false⟩, ⟨9375, 9392, 2048, 44, 16, 1, false⟩,
   ⟨18784, 18801, 4096, 50, 14, 1, false⟩, ⟨18801, 18818, 4096, 50, 14, 1, false⟩,
   ⟨18818, 18835, 4096, 50, 14, 1, false⟩, ⟨18835, 18852, 4096, 50, 15, 1, false⟩,
   ⟨18852, 18869, 4096, 50, 15, 1, false⟩, ⟨18869, 18886, 4096, 50, 15, 1, false⟩,
   ⟨18886, 18903, 4096, 50, 16, 1, false⟩, ⟨18903, 18920, 4096, 50, 16, 1, false⟩,
   ⟨18920, 18937, 4096, 50, 16, 1, false⟩, ⟨18937, 18954, 4096, 50, 16, 1, false⟩,
   ⟨18954, 18971, 4096, 50, 16, 1, false⟩, ⟨18971, 18988, 4096, 50, 16, 1, false⟩,
   ⟨18988, 19005, 4096, 50, 16, 1, false⟩, ⟨19005, 19022, 4096, 50, 16, 1, false⟩,
   ⟨19022, 19039, 4096, 50, 16, 1, false⟩, ⟨19039, 19056, 4096, 50, 15, 1, false⟩,
   ⟨19056, 19073, 4096, 50, 15, 1, false⟩, ⟨19073, 19090, 4096, 50, 15, 1, false⟩,
   ⟨19090, 19107, 4096, 50, 14, 1, false⟩, ⟨19107, 19124, 4096, 50, 14, 1, false⟩,
   ⟨9562, 9579, 2048, 44, 16, 1, false⟩, ⟨9579, 9596, 2048, 44, 15, 1, false⟩,
   ⟨9596, 9613, 2048, 44, 14, 1, false⟩, ⟨9613, 9630, 2048, 44, 14, 1, false⟩,
   ⟨9630, 9647, 2048, 44, 14, 1, false⟩, ⟨9647, 9664, 2048, 44, 14, 1, false⟩,
   ⟨9664, 9681, 2048, 44, 14, 1, false⟩, ⟨9681, 9698, 2048, 44, 13, 1, false⟩,
   ⟨9698, 9715, 2048, 44, 13, 1, false⟩, ⟨9715, 9749, 2048, 44, 16, 1, false⟩,
   ⟨9749, 9766, 2048, 44, 12, 1, false⟩]
private theorem m9t04_06b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 3 48 1 9766 2048 9222 2048 m9t04_06b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g0_40 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_06b_od3_g0 :
    OnRect 1033 1034 2782 2783 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_06b_alpha 48 1 3
        9222 2048 9766 2048) :=
  m9t04_06b_gOddSeg 3 9222 2048 (by decide) 9766 2048 (by decide)
    m9t04_06b_od3_g0_boxes rfl m9t04_06b_od3_g0_ok

private theorem m9t04_06b_od3_g1_0 :
    m9t04_06b_odBoxOk 3
      ⟨6089, 6109, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g1_1 :
    m9t04_06b_odBoxOk 3
      ⟨6109, 6129, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g1_2 :
    m9t04_06b_odBoxOk 3
      ⟨6129, 6149, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g1_3 :
    m9t04_06b_odBoxOk 3
      ⟨6149, 6169, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g1_4 :
    m9t04_06b_odBoxOk 3
      ⟨6169, 6189, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g1_5 :
    m9t04_06b_odBoxOk 3
      ⟨6189, 6209, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g1_6 :
    m9t04_06b_odBoxOk 3
      ⟨6209, 6229, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_g1_7 :
    m9t04_06b_odBoxOk 3
      ⟨6229, 6249, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t04_06b_od3_g1_boxes : List OddFastBox :=
  [⟨6089, 6109, 1024, 43, 14, 1, false⟩, ⟨6109, 6129, 1024, 43, 14, 1, false⟩,
   ⟨6129, 6149, 1024, 43, 14, 1, false⟩, ⟨6149, 6169, 1024, 42, 14, 1, false⟩,
   ⟨6169, 6189, 1024, 42, 14, 1, false⟩, ⟨6189, 6209, 1024, 42, 14, 1, false⟩,
   ⟨6209, 6229, 1024, 42, 14, 1, false⟩, ⟨6229, 6249, 1024, 42, 13, 1, false⟩]
private theorem m9t04_06b_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 3 48 1 6249 1024 6089 1024 m9t04_06b_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od3_g1_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_06b_od3_g1 :
    OnRect 1033 1034 2782 2783 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_06b_alpha 48 1 3
        6089 1024 6249 1024) :=
  m9t04_06b_gOddSeg 3 6089 1024 (by decide) 6249 1024 (by decide)
    m9t04_06b_od3_g1_boxes rfl m9t04_06b_od3_g1_ok

private theorem m9t04_06b_od4_g0_0 :
    m9t04_06b_odBoxOk 4
      ⟨320, 321, 64, 43, 15, 1, true⟩ = true := by
  decide +kernel
private def m9t04_06b_od4_g0_boxes : List OddFastBox :=
  [⟨320, 321, 64, 43, 15, 1, true⟩]
private theorem m9t04_06b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 4 48 1 321 64 320 64 m9t04_06b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od4_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_06b_od4_g0 :
    OnRect 1033 1034 2782 2783 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_06b_alpha 48 1 4
        320 64 321 64) :=
  m9t04_06b_gOddSeg 4 320 64 (by decide) 321 64 (by decide)
    m9t04_06b_od4_g0_boxes rfl m9t04_06b_od4_g0_ok

private theorem m9t04_06b_od4_g1_0 :
    m9t04_06b_odBoxOk 4
      ⟨6235, 6245, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_g1_1 :
    m9t04_06b_odBoxOk 4
      ⟨6245, 6255, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_g1_2 :
    m9t04_06b_odBoxOk 4
      ⟨6255, 6265, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_g1_3 :
    m9t04_06b_odBoxOk 4
      ⟨6265, 6275, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_g1_4 :
    m9t04_06b_odBoxOk 4
      ⟨6275, 6285, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_g1_5 :
    m9t04_06b_odBoxOk 4
      ⟨6285, 6295, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_g1_6 :
    m9t04_06b_odBoxOk 4
      ⟨6295, 6305, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_g1_7 :
    m9t04_06b_odBoxOk 4
      ⟨6305, 6315, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t04_06b_od4_g1_boxes : List OddFastBox :=
  [⟨6235, 6245, 1024, 42, 13, 1, false⟩, ⟨6245, 6255, 1024, 42, 13, 1, false⟩,
   ⟨6255, 6265, 1024, 42, 14, 1, false⟩, ⟨6265, 6275, 1024, 42, 14, 1, false⟩,
   ⟨6275, 6285, 1024, 42, 14, 1, false⟩, ⟨6285, 6295, 1024, 42, 13, 1, false⟩,
   ⟨6295, 6305, 1024, 42, 13, 1, false⟩, ⟨6305, 6315, 1024, 42, 13, 1, false⟩]
private theorem m9t04_06b_od4_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 4 48 1 6315 1024 6235 1024 m9t04_06b_od4_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od4_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od4_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od4_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od4_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od4_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od4_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od4_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od4_g1_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_06b_od4_g1 :
    OnRect 1033 1034 2782 2783 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_06b_alpha 48 1 4
        6235 1024 6315 1024) :=
  m9t04_06b_gOddSeg 4 6235 1024 (by decide) 6315 1024 (by decide)
    m9t04_06b_od4_g1_boxes rfl m9t04_06b_od4_g1_ok

private theorem m9t04_06b_od5_g0_0 :
    m9t04_06b_odBoxOk 5
      ⟨6592, 6605, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_1 :
    m9t04_06b_odBoxOk 5
      ⟨6605, 6618, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_2 :
    m9t04_06b_odBoxOk 5
      ⟨6618, 6631, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_3 :
    m9t04_06b_odBoxOk 5
      ⟨6631, 6644, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_4 :
    m9t04_06b_odBoxOk 5
      ⟨6644, 6657, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_5 :
    m9t04_06b_odBoxOk 5
      ⟨13314, 13327, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_6 :
    m9t04_06b_odBoxOk 5
      ⟨13327, 13340, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_7 :
    m9t04_06b_odBoxOk 5
      ⟨13340, 13353, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_8 :
    m9t04_06b_odBoxOk 5
      ⟨13353, 13366, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_9 :
    m9t04_06b_odBoxOk 5
      ⟨13366, 13379, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_10 :
    m9t04_06b_odBoxOk 5
      ⟨13379, 13392, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_11 :
    m9t04_06b_odBoxOk 5
      ⟨13392, 13405, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_12 :
    m9t04_06b_odBoxOk 5
      ⟨13405, 13418, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_13 :
    m9t04_06b_odBoxOk 5
      ⟨13418, 13431, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_14 :
    m9t04_06b_odBoxOk 5
      ⟨13431, 13457, 2048, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_15 :
    m9t04_06b_odBoxOk 5
      ⟨13457, 13483, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_16 :
    m9t04_06b_odBoxOk 5
      ⟨13483, 13509, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_17 :
    m9t04_06b_odBoxOk 5
      ⟨13509, 13535, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_18 :
    m9t04_06b_odBoxOk 5
      ⟨13535, 13561, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_19 :
    m9t04_06b_odBoxOk 5
      ⟨27122, 27161, 4096, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g0_20 :
    m9t04_06b_odBoxOk 5
      ⟨27161, 27200, 4096, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04_06b_od5_g0_boxes : List OddFastBox :=
  [⟨6592, 6605, 1024, 42, 13, 1, true⟩, ⟨6605, 6618, 1024, 42, 14, 1, true⟩,
   ⟨6618, 6631, 1024, 42, 14, 1, true⟩, ⟨6631, 6644, 1024, 42, 14, 1, true⟩,
   ⟨6644, 6657, 1024, 42, 14, 1, true⟩, ⟨13314, 13327, 2048, 48, 14, 1, false⟩,
   ⟨13327, 13340, 2048, 48, 14, 1, false⟩, ⟨13340, 13353, 2048, 48, 14, 1, false⟩,
   ⟨13353, 13366, 2048, 48, 14, 1, false⟩, ⟨13366, 13379, 2048, 48, 13, 1, false⟩,
   ⟨13379, 13392, 2048, 48, 13, 1, false⟩, ⟨13392, 13405, 2048, 48, 13, 1, false⟩,
   ⟨13405, 13418, 2048, 48, 13, 1, false⟩, ⟨13418, 13431, 2048, 48, 13, 1, false⟩,
   ⟨13431, 13457, 2048, 42, 16, 1, false⟩, ⟨13457, 13483, 2048, 42, 14, 1, false⟩,
   ⟨13483, 13509, 2048, 42, 14, 1, false⟩, ⟨13509, 13535, 2048, 42, 14, 1, false⟩,
   ⟨13535, 13561, 2048, 42, 13, 1, false⟩, ⟨27122, 27161, 4096, 42, 12, 1, false⟩,
   ⟨27161, 27200, 4096, 42, 12, 1, false⟩]
private theorem m9t04_06b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 5 48 1 27200 4096 6592 1024 m9t04_06b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g0_20 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_06b_od5_g0 :
    OnRect 1033 1034 2782 2783 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_06b_alpha 48 1 5
        6592 1024 27200 4096) :=
  m9t04_06b_gOddSeg 5 6592 1024 (by decide) 27200 4096 (by decide)
    m9t04_06b_od5_g0_boxes rfl m9t04_06b_od5_g0_ok

private theorem m9t04_06b_od5_g1_0 :
    m9t04_06b_odBoxOk 5
      ⟨6959, 6975, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_1 :
    m9t04_06b_odBoxOk 5
      ⟨6975, 6991, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_2 :
    m9t04_06b_odBoxOk 5
      ⟨6991, 7007, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_3 :
    m9t04_06b_odBoxOk 5
      ⟨7007, 7015, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_4 :
    m9t04_06b_odBoxOk 5
      ⟨7015, 7023, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_5 :
    m9t04_06b_odBoxOk 5
      ⟨7023, 7031, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_6 :
    m9t04_06b_odBoxOk 5
      ⟨7031, 7039, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_7 :
    m9t04_06b_odBoxOk 5
      ⟨7039, 7047, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_8 :
    m9t04_06b_odBoxOk 5
      ⟨7047, 7055, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_9 :
    m9t04_06b_odBoxOk 5
      ⟨7055, 7063, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_10 :
    m9t04_06b_odBoxOk 5
      ⟨7063, 7071, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_11 :
    m9t04_06b_odBoxOk 5
      ⟨7071, 7079, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_12 :
    m9t04_06b_odBoxOk 5
      ⟨7079, 7087, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_13 :
    m9t04_06b_odBoxOk 5
      ⟨7087, 7095, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_14 :
    m9t04_06b_odBoxOk 5
      ⟨7095, 7103, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_15 :
    m9t04_06b_odBoxOk 5
      ⟨7103, 7111, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_16 :
    m9t04_06b_odBoxOk 5
      ⟨7111, 7119, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_17 :
    m9t04_06b_odBoxOk 5
      ⟨7119, 7127, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_18 :
    m9t04_06b_odBoxOk 5
      ⟨7127, 7135, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_19 :
    m9t04_06b_odBoxOk 5
      ⟨7135, 7143, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_20 :
    m9t04_06b_odBoxOk 5
      ⟨7143, 7151, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_21 :
    m9t04_06b_odBoxOk 5
      ⟨7151, 7159, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_22 :
    m9t04_06b_odBoxOk 5
      ⟨7159, 7167, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_23 :
    m9t04_06b_odBoxOk 5
      ⟨7167, 7175, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_24 :
    m9t04_06b_odBoxOk 5
      ⟨7175, 7183, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_25 :
    m9t04_06b_odBoxOk 5
      ⟨7183, 7199, 1024, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od5_g1_26 :
    m9t04_06b_odBoxOk 5
      ⟨7199, 7215, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t04_06b_od5_g1_boxes : List OddFastBox :=
  [⟨6959, 6975, 1024, 42, 14, 1, false⟩, ⟨6975, 6991, 1024, 42, 14, 1, false⟩,
   ⟨6991, 7007, 1024, 42, 14, 1, false⟩, ⟨7007, 7015, 1024, 42, 12, 1, false⟩,
   ⟨7015, 7023, 1024, 42, 12, 1, false⟩, ⟨7023, 7031, 1024, 42, 12, 1, false⟩,
   ⟨7031, 7039, 1024, 42, 13, 1, false⟩, ⟨7039, 7047, 1024, 42, 13, 1, false⟩,
   ⟨7047, 7055, 1024, 42, 13, 1, false⟩, ⟨7055, 7063, 1024, 42, 13, 1, false⟩,
   ⟨7063, 7071, 1024, 42, 13, 1, false⟩, ⟨7071, 7079, 1024, 42, 13, 1, false⟩,
   ⟨7079, 7087, 1024, 42, 14, 1, false⟩, ⟨7087, 7095, 1024, 42, 14, 1, false⟩,
   ⟨7095, 7103, 1024, 42, 14, 1, false⟩, ⟨7103, 7111, 1024, 42, 14, 1, false⟩,
   ⟨7111, 7119, 1024, 42, 14, 1, false⟩, ⟨7119, 7127, 1024, 42, 14, 1, false⟩,
   ⟨7127, 7135, 1024, 42, 14, 1, false⟩, ⟨7135, 7143, 1024, 42, 14, 1, false⟩,
   ⟨7143, 7151, 1024, 42, 14, 1, false⟩, ⟨7151, 7159, 1024, 42, 13, 1, false⟩,
   ⟨7159, 7167, 1024, 42, 13, 1, false⟩, ⟨7167, 7175, 1024, 42, 13, 1, false⟩,
   ⟨7175, 7183, 1024, 41, 12, 1, false⟩, ⟨7183, 7199, 1024, 41, 16, 1, false⟩,
   ⟨7199, 7215, 1024, 41, 14, 1, false⟩]
private theorem m9t04_06b_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 5 48 1 7215 1024 6959 1024 m9t04_06b_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od5_g1_26 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_06b_od5_g1 :
    OnRect 1033 1034 2782 2783 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_06b_alpha 48 1 5
        6959 1024 7215 1024) :=
  m9t04_06b_gOddSeg 5 6959 1024 (by decide) 7215 1024 (by decide)
    m9t04_06b_od5_g1_boxes rfl m9t04_06b_od5_g1_ok

private theorem m9t04_06b_od6_g0_0 :
    m9t04_06b_odBoxOk 6
      ⟨4023, 4029, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od6_g0_1 :
    m9t04_06b_odBoxOk 6
      ⟨4029, 4032, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od6_g0_2 :
    m9t04_06b_odBoxOk 6
      ⟨4032, 4035, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od6_g0_3 :
    m9t04_06b_odBoxOk 6
      ⟨4035, 4038, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od6_g0_4 :
    m9t04_06b_odBoxOk 6
      ⟨2019, 2022, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od6_g0_5 :
    m9t04_06b_odBoxOk 6
      ⟨4044, 4047, 512, 47, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04_06b_od6_g0_boxes : List OddFastBox :=
  [⟨4023, 4029, 512, 41, 14, 1, false⟩, ⟨4029, 4032, 512, 47, 13, 1, false⟩,
   ⟨4032, 4035, 512, 47, 13, 1, false⟩, ⟨4035, 4038, 512, 47, 13, 1, false⟩,
   ⟨2019, 2022, 256, 41, 14, 1, false⟩, ⟨4044, 4047, 512, 47, 12, 1, false⟩]
private theorem m9t04_06b_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 6 48 1 4047 512 4023 512 m9t04_06b_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od6_g0_5 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_06b_od6_g0 :
    OnRect 1033 1034 2782 2783 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_06b_alpha 48 1 6
        4023 512 4047 512) :=
  m9t04_06b_gOddSeg 6 4023 512 (by decide) 4047 512 (by decide)
    m9t04_06b_od6_g0_boxes rfl m9t04_06b_od6_g0_ok

private theorem m9t04_06b_od7_g0_0 :
    m9t04_06b_odBoxOk 7
      ⟨9049, 9065, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od7_g0_1 :
    m9t04_06b_odBoxOk 7
      ⟨9065, 9081, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04_06b_od7_g0_boxes : List OddFastBox :=
  [⟨9049, 9065, 1024, 40, 13, 1, false⟩, ⟨9065, 9081, 1024, 40, 12, 1, false⟩]
private theorem m9t04_06b_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 7 48 1 9081 1024 9049 1024 m9t04_06b_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od7_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_06b_od7_g0 :
    OnRect 1033 1034 2782 2783 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_06b_alpha 48 1 7
        9049 1024 9081 1024) :=
  m9t04_06b_gOddSeg 7 9049 1024 (by decide) 9081 1024 (by decide)
    m9t04_06b_od7_g0_boxes rfl m9t04_06b_od7_g0_ok

private theorem m9t04_06b_od8_g0_0 :
    m9t04_06b_odBoxOk 8
      ⟨10389, 10413, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od8_g0_1 :
    m9t04_06b_odBoxOk 8
      ⟨10413, 10437, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t04_06b_od8_g0_boxes : List OddFastBox :=
  [⟨10389, 10413, 1024, 38, 13, 1, false⟩, ⟨10413, 10437, 1024, 38, 13, 1, false⟩]
private theorem m9t04_06b_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 8 48 1 10437 1024 10389 1024 m9t04_06b_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_06b_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_06b_od8_g0 :
    OnRect 1033 1034 2782 2783 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_06b_alpha 48 1 8
        10389 1024 10437 1024) :=
  m9t04_06b_gOddSeg 8 10389 1024 (by decide) 10437 1024 (by decide)
    m9t04_06b_od8_g0_boxes rfl m9t04_06b_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
