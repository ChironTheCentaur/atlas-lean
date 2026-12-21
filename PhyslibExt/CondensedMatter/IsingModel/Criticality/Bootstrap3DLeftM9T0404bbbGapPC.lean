/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0404bbbCore

/-!
# Tile-level gap boxes for `m9t04_04bbb` (windows the parent `pcp006` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t04_04bbb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t04_04bbb_m11 m9t04_04bbb_m12 m9t04_04bbb_m22
      m9t04_04bbb_m11Col m9t04_04bbb_m12Col m9t04_04bbb_m22Col
      m9t04_04bbb_hsI m9t04_04bbb_hσI m9t04_04bbb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2067 2068 5561 5562 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t04_04bbb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t04_04bbb_m11 m9t04_04bbb_m12 m9t04_04bbb_m22
    m9t04_04bbb_m11Col m9t04_04bbb_m12Col m9t04_04bbb_m22Col
    (by decide) (by decide) (by decide) m9t04_04bbb_mat_ok
    m9t04_04bbb_m11Col_ok m9t04_04bbb_m12Col_ok m9t04_04bbb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t04_04bbb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t04_04bbb_pPos m9t04_04bbb_pNeg
      m9t04_04bbb_pPosCol m9t04_04bbb_pNegCol
      2067 2068 5561 5562 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2067 2068 5561 5562 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t04_04bbb_δ0I.Mem s35_scale
      (((5561 + 5562 - (2067 + 2068) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t04_04bbb_hδI.Mem s35_scale
      (((5562 - 5561 + (2068 - 2067) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t04_04bbb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t04_04bbb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t04_04bbb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t04_04bbb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t04_04bbb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t04_04bbb_psi_ok
    m9t04_04bbb_pPosCol_ok m9t04_04bbb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t04_04bbb_ev2_g0_0 :
    m9t04_04bbb_evBoxOk 2
      ⟨768, 769, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_ev2_g0_1 :
    m9t04_04bbb_evBoxOk 2
      ⟨769, 771, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_ev2_g0_2 :
    m9t04_04bbb_evBoxOk 2
      ⟨771, 772, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private def m9t04_04bbb_ev2_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 7, 1⟩, ⟨769, 771, 256, 23, 7, 1⟩, ⟨771, 772, 256, 27, 6, 1⟩]
private theorem m9t04_04bbb_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbb_m11 m9t04_04bbb_m12 m9t04_04bbb_m22
      m9t04_04bbb_m11Col m9t04_04bbb_m12Col m9t04_04bbb_m22Col
      m9t04_04bbb_hsI m9t04_04bbb_hσI m9t04_04bbb_heI
      2 48 1 772 256 768 256 m9t04_04bbb_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9t04_04bbb_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t04_04bbb_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t04_04bbb_ev2_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m9t04_04bbb_ev2_g0 :
    OnRect 2067 2068 5561 5562 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbb_alpha 48 1 2
        768 256 772 256) :=
  m9t04_04bbb_gEvenSeg 2 768 256 (by decide) 772 256 (by decide)
    m9t04_04bbb_ev2_g0_boxes rfl m9t04_04bbb_ev2_g0_ok

private theorem m9t04_04bbb_ev4_g0_0 :
    m9t04_04bbb_evBoxOk 4
      ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_ev4_g0_1 :
    m9t04_04bbb_evBoxOk 4
      ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_ev4_g0_2 :
    m9t04_04bbb_evBoxOk 4
      ⟨1283, 1284, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private def m9t04_04bbb_ev4_g0_boxes : List EvenFastBox :=
  [⟨1280, 1281, 256, 26, 7, 1⟩, ⟨1281, 1283, 256, 22, 6, 1⟩, ⟨1283, 1284, 256, 26, 6, 1⟩]
private theorem m9t04_04bbb_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbb_m11 m9t04_04bbb_m12 m9t04_04bbb_m22
      m9t04_04bbb_m11Col m9t04_04bbb_m12Col m9t04_04bbb_m22Col
      m9t04_04bbb_hsI m9t04_04bbb_hσI m9t04_04bbb_heI
      4 48 1 1284 256 1280 256 m9t04_04bbb_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9t04_04bbb_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t04_04bbb_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t04_04bbb_ev4_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m9t04_04bbb_ev4_g0 :
    OnRect 2067 2068 5561 5562 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbb_alpha 48 1 4
        1280 256 1284 256) :=
  m9t04_04bbb_gEvenSeg 4 1280 256 (by decide) 1284 256 (by decide)
    m9t04_04bbb_ev4_g0_boxes rfl m9t04_04bbb_ev4_g0_ok

private theorem m9t04_04bbb_od0_g0_0 :
    m9t04_04bbb_odBoxOk 0
      ⟨6815, 6825, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od0_g0_1 :
    m9t04_04bbb_odBoxOk 0
      ⟨6825, 6835, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od0_g0_2 :
    m9t04_04bbb_odBoxOk 0
      ⟨6835, 6845, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od0_g0_3 :
    m9t04_04bbb_odBoxOk 0
      ⟨6845, 6855, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od0_g0_4 :
    m9t04_04bbb_odBoxOk 0
      ⟨6855, 6865, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od0_g0_5 :
    m9t04_04bbb_odBoxOk 0
      ⟨6865, 6875, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od0_g0_6 :
    m9t04_04bbb_odBoxOk 0
      ⟨6875, 6885, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od0_g0_7 :
    m9t04_04bbb_odBoxOk 0
      ⟨6885, 6895, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbb_od0_g0_boxes : List OddFastBox :=
  [⟨6815, 6825, 1024, 42, 12, 1, false⟩, ⟨6825, 6835, 1024, 42, 13, 1, false⟩,
   ⟨6835, 6845, 1024, 42, 13, 1, false⟩, ⟨6845, 6855, 1024, 42, 13, 1, false⟩,
   ⟨6855, 6865, 1024, 42, 13, 1, false⟩, ⟨6865, 6875, 1024, 42, 13, 1, false⟩,
   ⟨6875, 6885, 1024, 42, 13, 1, false⟩, ⟨6885, 6895, 1024, 42, 12, 1, false⟩]
private theorem m9t04_04bbb_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbb_pPos m9t04_04bbb_pNeg m9t04_04bbb_pPosCol m9t04_04bbb_pNegCol
      2067 2068 5561 5562 4000 0 48 1 6895 1024 6815 1024 m9t04_04bbb_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od0_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od0_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od0_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od0_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od0_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbb_od0_g0 :
    OnRect 2067 2068 5561 5562 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbb_alpha 48 1 0
        6815 1024 6895 1024) :=
  m9t04_04bbb_gOddSeg 0 6815 1024 (by decide) 6895 1024 (by decide)
    m9t04_04bbb_od0_g0_boxes rfl m9t04_04bbb_od0_g0_ok

private theorem m9t04_04bbb_od2_g0_0 :
    m9t04_04bbb_odBoxOk 2
      ⟨4024, 4037, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_1 :
    m9t04_04bbb_odBoxOk 2
      ⟨4037, 4050, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_2 :
    m9t04_04bbb_odBoxOk 2
      ⟨4050, 4063, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_3 :
    m9t04_04bbb_odBoxOk 2
      ⟨4063, 4076, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_4 :
    m9t04_04bbb_odBoxOk 2
      ⟨4076, 4089, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_5 :
    m9t04_04bbb_odBoxOk 2
      ⟨4089, 4102, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_6 :
    m9t04_04bbb_odBoxOk 2
      ⟨4102, 4115, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_7 :
    m9t04_04bbb_odBoxOk 2
      ⟨8230, 8243, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_8 :
    m9t04_04bbb_odBoxOk 2
      ⟨8243, 8256, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_9 :
    m9t04_04bbb_odBoxOk 2
      ⟨8256, 8269, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_10 :
    m9t04_04bbb_odBoxOk 2
      ⟨8269, 8282, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_11 :
    m9t04_04bbb_odBoxOk 2
      ⟨8282, 8295, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_12 :
    m9t04_04bbb_odBoxOk 2
      ⟨8295, 8308, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_13 :
    m9t04_04bbb_odBoxOk 2
      ⟨8308, 8321, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_14 :
    m9t04_04bbb_odBoxOk 2
      ⟨8321, 8334, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_15 :
    m9t04_04bbb_odBoxOk 2
      ⟨8334, 8347, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_16 :
    m9t04_04bbb_odBoxOk 2
      ⟨8347, 8360, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_17 :
    m9t04_04bbb_odBoxOk 2
      ⟨8360, 8373, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_18 :
    m9t04_04bbb_odBoxOk 2
      ⟨8373, 8386, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_19 :
    m9t04_04bbb_odBoxOk 2
      ⟨8386, 8399, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_20 :
    m9t04_04bbb_odBoxOk 2
      ⟨8399, 8412, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_21 :
    m9t04_04bbb_odBoxOk 2
      ⟨8412, 8425, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_22 :
    m9t04_04bbb_odBoxOk 2
      ⟨8425, 8438, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_23 :
    m9t04_04bbb_odBoxOk 2
      ⟨8438, 8451, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_24 :
    m9t04_04bbb_odBoxOk 2
      ⟨8451, 8464, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_25 :
    m9t04_04bbb_odBoxOk 2
      ⟨8464, 8477, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_26 :
    m9t04_04bbb_odBoxOk 2
      ⟨8477, 8490, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_27 :
    m9t04_04bbb_odBoxOk 2
      ⟨4245, 4258, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_28 :
    m9t04_04bbb_odBoxOk 2
      ⟨4258, 4271, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_29 :
    m9t04_04bbb_odBoxOk 2
      ⟨4271, 4284, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_30 :
    m9t04_04bbb_odBoxOk 2
      ⟨4284, 4297, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_31 :
    m9t04_04bbb_odBoxOk 2
      ⟨4297, 4310, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_32 :
    m9t04_04bbb_odBoxOk 2
      ⟨4310, 4323, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_33 :
    m9t04_04bbb_odBoxOk 2
      ⟨4323, 4336, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_34 :
    m9t04_04bbb_odBoxOk 2
      ⟨4336, 4349, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_35 :
    m9t04_04bbb_odBoxOk 2
      ⟨4349, 4362, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_36 :
    m9t04_04bbb_odBoxOk 2
      ⟨4362, 4375, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_37 :
    m9t04_04bbb_odBoxOk 2
      ⟨4375, 4388, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_38 :
    m9t04_04bbb_odBoxOk 2
      ⟨4388, 4401, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_39 :
    m9t04_04bbb_odBoxOk 2
      ⟨4401, 4414, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_40 :
    m9t04_04bbb_odBoxOk 2
      ⟨4414, 4427, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g0_41 :
    m9t04_04bbb_odBoxOk 2
      ⟨4427, 4440, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbb_od2_g0_boxes : List OddFastBox :=
  [⟨4024, 4037, 1024, 45, 13, 1, false⟩, ⟨4037, 4050, 1024, 45, 13, 1, false⟩,
   ⟨4050, 4063, 1024, 45, 13, 1, false⟩, ⟨4063, 4076, 1024, 45, 13, 1, false⟩,
   ⟨4076, 4089, 1024, 45, 14, 1, false⟩, ⟨4089, 4102, 1024, 45, 15, 1, false⟩,
   ⟨4102, 4115, 1024, 44, 15, 1, false⟩, ⟨8230, 8243, 2048, 50, 14, 1, false⟩,
   ⟨8243, 8256, 2048, 50, 14, 1, false⟩, ⟨8256, 8269, 2048, 50, 14, 1, false⟩,
   ⟨8269, 8282, 2048, 50, 14, 1, false⟩, ⟨8282, 8295, 2048, 50, 15, 1, false⟩,
   ⟨8295, 8308, 2048, 50, 15, 1, false⟩, ⟨8308, 8321, 2048, 50, 15, 1, false⟩,
   ⟨8321, 8334, 2048, 50, 15, 1, false⟩, ⟨8334, 8347, 2048, 50, 15, 1, false⟩,
   ⟨8347, 8360, 2048, 50, 15, 1, false⟩, ⟨8360, 8373, 2048, 50, 15, 1, false⟩,
   ⟨8373, 8386, 2048, 50, 15, 1, false⟩, ⟨8386, 8399, 2048, 50, 15, 1, false⟩,
   ⟨8399, 8412, 2048, 50, 15, 1, false⟩, ⟨8412, 8425, 2048, 50, 15, 1, false⟩,
   ⟨8425, 8438, 2048, 50, 15, 1, false⟩, ⟨8438, 8451, 2048, 50, 14, 1, false⟩,
   ⟨8451, 8464, 2048, 50, 14, 1, false⟩, ⟨8464, 8477, 2048, 50, 14, 1, false⟩,
   ⟨8477, 8490, 2048, 50, 14, 1, false⟩, ⟨4245, 4258, 1024, 44, 16, 1, false⟩,
   ⟨4258, 4271, 1024, 44, 15, 1, false⟩, ⟨4271, 4284, 1024, 44, 15, 1, false⟩,
   ⟨4284, 4297, 1024, 44, 14, 1, false⟩, ⟨4297, 4310, 1024, 44, 14, 1, false⟩,
   ⟨4310, 4323, 1024, 44, 13, 1, false⟩, ⟨4323, 4336, 1024, 44, 13, 1, false⟩,
   ⟨4336, 4349, 1024, 44, 13, 1, false⟩, ⟨4349, 4362, 1024, 44, 13, 1, false⟩,
   ⟨4362, 4375, 1024, 44, 13, 1, false⟩, ⟨4375, 4388, 1024, 44, 13, 1, false⟩,
   ⟨4388, 4401, 1024, 44, 13, 1, false⟩, ⟨4401, 4414, 1024, 44, 13, 1, false⟩,
   ⟨4414, 4427, 1024, 44, 13, 1, false⟩, ⟨4427, 4440, 1024, 44, 13, 1, false⟩]
private theorem m9t04_04bbb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbb_pPos m9t04_04bbb_pNeg m9t04_04bbb_pPosCol m9t04_04bbb_pNegCol
      2067 2068 5561 5562 4000 2 48 1 4440 1024 4024 1024 m9t04_04bbb_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g0_41 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbb_od2_g0 :
    OnRect 2067 2068 5561 5562 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbb_alpha 48 1 2
        4024 1024 4440 1024) :=
  m9t04_04bbb_gOddSeg 2 4024 1024 (by decide) 4440 1024 (by decide)
    m9t04_04bbb_od2_g0_boxes rfl m9t04_04bbb_od2_g0_ok

private theorem m9t04_04bbb_od2_g1_0 :
    m9t04_04bbb_odBoxOk 2
      ⟨5314, 5329, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_1 :
    m9t04_04bbb_odBoxOk 2
      ⟨5329, 5344, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_2 :
    m9t04_04bbb_odBoxOk 2
      ⟨5344, 5359, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_3 :
    m9t04_04bbb_odBoxOk 2
      ⟨5359, 5374, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_4 :
    m9t04_04bbb_odBoxOk 2
      ⟨5374, 5389, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_5 :
    m9t04_04bbb_odBoxOk 2
      ⟨5389, 5404, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_6 :
    m9t04_04bbb_odBoxOk 2
      ⟨5404, 5419, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_7 :
    m9t04_04bbb_odBoxOk 2
      ⟨5419, 5434, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_8 :
    m9t04_04bbb_odBoxOk 2
      ⟨5434, 5449, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_9 :
    m9t04_04bbb_odBoxOk 2
      ⟨5449, 5464, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_10 :
    m9t04_04bbb_odBoxOk 2
      ⟨5464, 5479, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_11 :
    m9t04_04bbb_odBoxOk 2
      ⟨5479, 5494, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_12 :
    m9t04_04bbb_odBoxOk 2
      ⟨5494, 5509, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_13 :
    m9t04_04bbb_odBoxOk 2
      ⟨5509, 5524, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_14 :
    m9t04_04bbb_odBoxOk 2
      ⟨5524, 5539, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_15 :
    m9t04_04bbb_odBoxOk 2
      ⟨5539, 5554, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_16 :
    m9t04_04bbb_odBoxOk 2
      ⟨5554, 5569, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_17 :
    m9t04_04bbb_odBoxOk 2
      ⟨5569, 5584, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_18 :
    m9t04_04bbb_odBoxOk 2
      ⟨5584, 5599, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_19 :
    m9t04_04bbb_odBoxOk 2
      ⟨5599, 5614, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_20 :
    m9t04_04bbb_odBoxOk 2
      ⟨5614, 5629, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_21 :
    m9t04_04bbb_odBoxOk 2
      ⟨5629, 5644, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_22 :
    m9t04_04bbb_odBoxOk 2
      ⟨5644, 5659, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_23 :
    m9t04_04bbb_odBoxOk 2
      ⟨5659, 5674, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_24 :
    m9t04_04bbb_odBoxOk 2
      ⟨5674, 5689, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_25 :
    m9t04_04bbb_odBoxOk 2
      ⟨5689, 5704, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_26 :
    m9t04_04bbb_odBoxOk 2
      ⟨5704, 5719, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_27 :
    m9t04_04bbb_odBoxOk 2
      ⟨5719, 5734, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_28 :
    m9t04_04bbb_odBoxOk 2
      ⟨5734, 5749, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_29 :
    m9t04_04bbb_odBoxOk 2
      ⟨5749, 5764, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_30 :
    m9t04_04bbb_odBoxOk 2
      ⟨5764, 5779, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od2_g1_31 :
    m9t04_04bbb_odBoxOk 2
      ⟨5779, 5794, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbb_od2_g1_boxes : List OddFastBox :=
  [⟨5314, 5329, 1024, 43, 13, 1, false⟩, ⟨5329, 5344, 1024, 43, 13, 1, false⟩,
   ⟨5344, 5359, 1024, 43, 13, 1, false⟩, ⟨5359, 5374, 1024, 43, 13, 1, false⟩,
   ⟨5374, 5389, 1024, 43, 13, 1, false⟩, ⟨5389, 5404, 1024, 43, 13, 1, false⟩,
   ⟨5404, 5419, 1024, 43, 13, 1, false⟩, ⟨5419, 5434, 1024, 43, 13, 1, false⟩,
   ⟨5434, 5449, 1024, 43, 13, 1, false⟩, ⟨5449, 5464, 1024, 43, 13, 1, false⟩,
   ⟨5464, 5479, 1024, 43, 13, 1, false⟩, ⟨5479, 5494, 1024, 43, 13, 1, false⟩,
   ⟨5494, 5509, 1024, 43, 13, 1, false⟩, ⟨5509, 5524, 1024, 43, 13, 1, false⟩,
   ⟨5524, 5539, 1024, 43, 13, 1, false⟩, ⟨5539, 5554, 1024, 43, 13, 1, false⟩,
   ⟨5554, 5569, 1024, 43, 14, 1, false⟩, ⟨5569, 5584, 1024, 43, 14, 1, false⟩,
   ⟨5584, 5599, 1024, 43, 14, 1, false⟩, ⟨5599, 5614, 1024, 43, 13, 1, false⟩,
   ⟨5614, 5629, 1024, 43, 13, 1, false⟩, ⟨5629, 5644, 1024, 43, 13, 1, false⟩,
   ⟨5644, 5659, 1024, 43, 13, 1, false⟩, ⟨5659, 5674, 1024, 43, 13, 1, false⟩,
   ⟨5674, 5689, 1024, 43, 13, 1, false⟩, ⟨5689, 5704, 1024, 43, 13, 1, false⟩,
   ⟨5704, 5719, 1024, 43, 13, 1, false⟩, ⟨5719, 5734, 1024, 43, 13, 1, false⟩,
   ⟨5734, 5749, 1024, 43, 13, 1, false⟩, ⟨5749, 5764, 1024, 43, 13, 1, false⟩,
   ⟨5764, 5779, 1024, 43, 13, 1, false⟩, ⟨5779, 5794, 1024, 43, 13, 1, false⟩]
private theorem m9t04_04bbb_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbb_pPos m9t04_04bbb_pNeg m9t04_04bbb_pPosCol m9t04_04bbb_pNegCol
      2067 2068 5561 5562 4000 2 48 1 5794 1024 5314 1024 m9t04_04bbb_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od2_g1_31 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbb_od2_g1 :
    OnRect 2067 2068 5561 5562 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbb_alpha 48 1 2
        5314 1024 5794 1024) :=
  m9t04_04bbb_gOddSeg 2 5314 1024 (by decide) 5794 1024 (by decide)
    m9t04_04bbb_od2_g1_boxes rfl m9t04_04bbb_od2_g1_ok

private theorem m9t04_04bbb_od3_g0_0 :
    m9t04_04bbb_odBoxOk 3
      ⟨9222, 9239, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_1 :
    m9t04_04bbb_odBoxOk 3
      ⟨9239, 9256, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_2 :
    m9t04_04bbb_odBoxOk 3
      ⟨9256, 9273, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_3 :
    m9t04_04bbb_odBoxOk 3
      ⟨9273, 9290, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_4 :
    m9t04_04bbb_odBoxOk 3
      ⟨9290, 9307, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_5 :
    m9t04_04bbb_odBoxOk 3
      ⟨9307, 9324, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_6 :
    m9t04_04bbb_odBoxOk 3
      ⟨9324, 9341, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_7 :
    m9t04_04bbb_odBoxOk 3
      ⟨9341, 9358, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_8 :
    m9t04_04bbb_odBoxOk 3
      ⟨9358, 9375, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_9 :
    m9t04_04bbb_odBoxOk 3
      ⟨18750, 18767, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_10 :
    m9t04_04bbb_odBoxOk 3
      ⟨18767, 18784, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_11 :
    m9t04_04bbb_odBoxOk 3
      ⟨18784, 18801, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_12 :
    m9t04_04bbb_odBoxOk 3
      ⟨18801, 18818, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_13 :
    m9t04_04bbb_odBoxOk 3
      ⟨18818, 18835, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_14 :
    m9t04_04bbb_odBoxOk 3
      ⟨18835, 18852, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_15 :
    m9t04_04bbb_odBoxOk 3
      ⟨18852, 18869, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_16 :
    m9t04_04bbb_odBoxOk 3
      ⟨18869, 18886, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_17 :
    m9t04_04bbb_odBoxOk 3
      ⟨18886, 18903, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_18 :
    m9t04_04bbb_odBoxOk 3
      ⟨37806, 37823, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_19 :
    m9t04_04bbb_odBoxOk 3
      ⟨37823, 37840, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_20 :
    m9t04_04bbb_odBoxOk 3
      ⟨37840, 37857, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_21 :
    m9t04_04bbb_odBoxOk 3
      ⟨37857, 37874, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_22 :
    m9t04_04bbb_odBoxOk 3
      ⟨37874, 37891, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_23 :
    m9t04_04bbb_odBoxOk 3
      ⟨37891, 37908, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_24 :
    m9t04_04bbb_odBoxOk 3
      ⟨37908, 37925, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_25 :
    m9t04_04bbb_odBoxOk 3
      ⟨37925, 37942, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_26 :
    m9t04_04bbb_odBoxOk 3
      ⟨37942, 37959, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_27 :
    m9t04_04bbb_odBoxOk 3
      ⟨37959, 37976, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_28 :
    m9t04_04bbb_odBoxOk 3
      ⟨37976, 37993, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_29 :
    m9t04_04bbb_odBoxOk 3
      ⟨37993, 38027, 8192, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_30 :
    m9t04_04bbb_odBoxOk 3
      ⟨38027, 38061, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_31 :
    m9t04_04bbb_odBoxOk 3
      ⟨38061, 38095, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_32 :
    m9t04_04bbb_odBoxOk 3
      ⟨38095, 38129, 8192, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_33 :
    m9t04_04bbb_odBoxOk 3
      ⟨38129, 38163, 8192, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_34 :
    m9t04_04bbb_odBoxOk 3
      ⟨38163, 38197, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_35 :
    m9t04_04bbb_odBoxOk 3
      ⟨38197, 38231, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_36 :
    m9t04_04bbb_odBoxOk 3
      ⟨38231, 38265, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_37 :
    m9t04_04bbb_odBoxOk 3
      ⟨38265, 38333, 8192, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_38 :
    m9t04_04bbb_odBoxOk 3
      ⟨38333, 38401, 8192, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_39 :
    m9t04_04bbb_odBoxOk 3
      ⟨38401, 38469, 8192, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_40 :
    m9t04_04bbb_odBoxOk 3
      ⟨38469, 38537, 8192, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_41 :
    m9t04_04bbb_odBoxOk 3
      ⟨38537, 38605, 8192, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_42 :
    m9t04_04bbb_odBoxOk 3
      ⟨38605, 38673, 8192, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_43 :
    m9t04_04bbb_odBoxOk 3
      ⟨38673, 38741, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_44 :
    m9t04_04bbb_odBoxOk 3
      ⟨38741, 38809, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_45 :
    m9t04_04bbb_odBoxOk 3
      ⟨38809, 38877, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_46 :
    m9t04_04bbb_odBoxOk 3
      ⟨38877, 39013, 8192, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g0_47 :
    m9t04_04bbb_odBoxOk 3
      ⟨39013, 39064, 8192, 50, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbb_od3_g0_boxes : List OddFastBox :=
  [⟨9222, 9239, 2048, 44, 13, 1, false⟩, ⟨9239, 9256, 2048, 44, 13, 1, false⟩,
   ⟨9256, 9273, 2048, 44, 14, 1, false⟩, ⟨9273, 9290, 2048, 44, 14, 1, false⟩,
   ⟨9290, 9307, 2048, 44, 14, 1, false⟩, ⟨9307, 9324, 2048, 44, 14, 1, false⟩,
   ⟨9324, 9341, 2048, 44, 14, 1, false⟩, ⟨9341, 9358, 2048, 44, 15, 1, false⟩,
   ⟨9358, 9375, 2048, 44, 16, 1, false⟩, ⟨18750, 18767, 4096, 50, 14, 1, false⟩,
   ⟨18767, 18784, 4096, 50, 14, 1, false⟩, ⟨18784, 18801, 4096, 50, 14, 1, false⟩,
   ⟨18801, 18818, 4096, 50, 14, 1, false⟩, ⟨18818, 18835, 4096, 50, 15, 1, false⟩,
   ⟨18835, 18852, 4096, 50, 15, 1, false⟩, ⟨18852, 18869, 4096, 50, 16, 1, false⟩,
   ⟨18869, 18886, 4096, 50, 16, 1, false⟩, ⟨18886, 18903, 4096, 50, 17, 1, false⟩,
   ⟨37806, 37823, 8192, 50, 16, 1, false⟩, ⟨37823, 37840, 8192, 50, 16, 1, false⟩,
   ⟨37840, 37857, 8192, 50, 16, 1, false⟩, ⟨37857, 37874, 8192, 50, 16, 1, false⟩,
   ⟨37874, 37891, 8192, 50, 16, 1, false⟩, ⟨37891, 37908, 8192, 50, 16, 1, false⟩,
   ⟨37908, 37925, 8192, 50, 16, 1, false⟩, ⟨37925, 37942, 8192, 50, 16, 1, false⟩,
   ⟨37942, 37959, 8192, 50, 16, 1, false⟩, ⟨37959, 37976, 8192, 50, 16, 1, false⟩,
   ⟨37976, 37993, 8192, 50, 16, 1, false⟩, ⟨37993, 38027, 8192, 50, 17, 1, false⟩,
   ⟨38027, 38061, 8192, 50, 16, 1, false⟩, ⟨38061, 38095, 8192, 50, 16, 1, false⟩,
   ⟨38095, 38129, 8192, 50, 15, 1, false⟩, ⟨38129, 38163, 8192, 50, 15, 1, false⟩,
   ⟨38163, 38197, 8192, 50, 14, 1, false⟩, ⟨38197, 38231, 8192, 50, 14, 1, false⟩,
   ⟨38231, 38265, 8192, 50, 14, 1, false⟩, ⟨38265, 38333, 8192, 44, 16, 1, false⟩,
   ⟨38333, 38401, 8192, 44, 15, 1, false⟩, ⟨38401, 38469, 8192, 44, 14, 1, false⟩,
   ⟨38469, 38537, 8192, 44, 14, 1, false⟩, ⟨38537, 38605, 8192, 44, 14, 1, false⟩,
   ⟨38605, 38673, 8192, 44, 14, 1, false⟩, ⟨38673, 38741, 8192, 44, 13, 1, false⟩,
   ⟨38741, 38809, 8192, 44, 13, 1, false⟩, ⟨38809, 38877, 8192, 44, 13, 1, false⟩,
   ⟨38877, 39013, 8192, 44, 15, 1, false⟩, ⟨39013, 39064, 8192, 50, 12, 1, false⟩]
private theorem m9t04_04bbb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbb_pPos m9t04_04bbb_pNeg m9t04_04bbb_pPosCol m9t04_04bbb_pNegCol
      2067 2068 5561 5562 4000 3 48 1 39064 8192 9222 2048 m9t04_04bbb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g0_47 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbb_od3_g0 :
    OnRect 2067 2068 5561 5562 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbb_alpha 48 1 3
        9222 2048 39064 8192) :=
  m9t04_04bbb_gOddSeg 3 9222 2048 (by decide) 39064 8192 (by decide)
    m9t04_04bbb_od3_g0_boxes rfl m9t04_04bbb_od3_g0_ok

private theorem m9t04_04bbb_od3_g1_0 :
    m9t04_04bbb_odBoxOk 3
      ⟨6089, 6109, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g1_1 :
    m9t04_04bbb_odBoxOk 3
      ⟨6109, 6129, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g1_2 :
    m9t04_04bbb_odBoxOk 3
      ⟨6129, 6149, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g1_3 :
    m9t04_04bbb_odBoxOk 3
      ⟨6149, 6169, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g1_4 :
    m9t04_04bbb_odBoxOk 3
      ⟨6169, 6189, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g1_5 :
    m9t04_04bbb_odBoxOk 3
      ⟨6189, 6209, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g1_6 :
    m9t04_04bbb_odBoxOk 3
      ⟨6209, 6229, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od3_g1_7 :
    m9t04_04bbb_odBoxOk 3
      ⟨6229, 6249, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbb_od3_g1_boxes : List OddFastBox :=
  [⟨6089, 6109, 1024, 43, 13, 1, false⟩, ⟨6109, 6129, 1024, 43, 13, 1, false⟩,
   ⟨6129, 6149, 1024, 43, 13, 1, false⟩, ⟨6149, 6169, 1024, 42, 13, 1, false⟩,
   ⟨6169, 6189, 1024, 42, 13, 1, false⟩, ⟨6189, 6209, 1024, 42, 13, 1, false⟩,
   ⟨6209, 6229, 1024, 42, 12, 1, false⟩, ⟨6229, 6249, 1024, 42, 12, 1, false⟩]
private theorem m9t04_04bbb_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbb_pPos m9t04_04bbb_pNeg m9t04_04bbb_pPosCol m9t04_04bbb_pNegCol
      2067 2068 5561 5562 4000 3 48 1 6249 1024 6089 1024 m9t04_04bbb_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od3_g1_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbb_od3_g1 :
    OnRect 2067 2068 5561 5562 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbb_alpha 48 1 3
        6089 1024 6249 1024) :=
  m9t04_04bbb_gOddSeg 3 6089 1024 (by decide) 6249 1024 (by decide)
    m9t04_04bbb_od3_g1_boxes rfl m9t04_04bbb_od3_g1_ok

private theorem m9t04_04bbb_od4_g0_0 :
    m9t04_04bbb_odBoxOk 4
      ⟨320, 321, 64, 43, 14, 1, true⟩ = true := by
  decide +kernel
private def m9t04_04bbb_od4_g0_boxes : List OddFastBox :=
  [⟨320, 321, 64, 43, 14, 1, true⟩]
private theorem m9t04_04bbb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbb_pPos m9t04_04bbb_pNeg m9t04_04bbb_pPosCol m9t04_04bbb_pNegCol
      2067 2068 5561 5562 4000 4 48 1 321 64 320 64 m9t04_04bbb_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od4_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbb_od4_g0 :
    OnRect 2067 2068 5561 5562 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbb_alpha 48 1 4
        320 64 321 64) :=
  m9t04_04bbb_gOddSeg 4 320 64 (by decide) 321 64 (by decide)
    m9t04_04bbb_od4_g0_boxes rfl m9t04_04bbb_od4_g0_ok

private theorem m9t04_04bbb_od4_g1_0 :
    m9t04_04bbb_odBoxOk 4
      ⟨6235, 6245, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od4_g1_1 :
    m9t04_04bbb_odBoxOk 4
      ⟨6245, 6255, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od4_g1_2 :
    m9t04_04bbb_odBoxOk 4
      ⟨6255, 6265, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od4_g1_3 :
    m9t04_04bbb_odBoxOk 4
      ⟨6265, 6275, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od4_g1_4 :
    m9t04_04bbb_odBoxOk 4
      ⟨6275, 6285, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od4_g1_5 :
    m9t04_04bbb_odBoxOk 4
      ⟨6285, 6295, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od4_g1_6 :
    m9t04_04bbb_odBoxOk 4
      ⟨6295, 6305, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od4_g1_7 :
    m9t04_04bbb_odBoxOk 4
      ⟨6305, 6315, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbb_od4_g1_boxes : List OddFastBox :=
  [⟨6235, 6245, 1024, 42, 12, 1, false⟩, ⟨6245, 6255, 1024, 42, 13, 1, false⟩,
   ⟨6255, 6265, 1024, 42, 13, 1, false⟩, ⟨6265, 6275, 1024, 42, 13, 1, false⟩,
   ⟨6275, 6285, 1024, 42, 13, 1, false⟩, ⟨6285, 6295, 1024, 42, 13, 1, false⟩,
   ⟨6295, 6305, 1024, 42, 12, 1, false⟩, ⟨6305, 6315, 1024, 42, 12, 1, false⟩]
private theorem m9t04_04bbb_od4_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbb_pPos m9t04_04bbb_pNeg m9t04_04bbb_pPosCol m9t04_04bbb_pNegCol
      2067 2068 5561 5562 4000 4 48 1 6315 1024 6235 1024 m9t04_04bbb_od4_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od4_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od4_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od4_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od4_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od4_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od4_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od4_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od4_g1_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbb_od4_g1 :
    OnRect 2067 2068 5561 5562 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbb_alpha 48 1 4
        6235 1024 6315 1024) :=
  m9t04_04bbb_gOddSeg 4 6235 1024 (by decide) 6315 1024 (by decide)
    m9t04_04bbb_od4_g1_boxes rfl m9t04_04bbb_od4_g1_ok

private theorem m9t04_04bbb_od5_g0_0 :
    m9t04_04bbb_odBoxOk 5
      ⟨6592, 6605, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_1 :
    m9t04_04bbb_odBoxOk 5
      ⟨6605, 6618, 1024, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_2 :
    m9t04_04bbb_odBoxOk 5
      ⟨13236, 13249, 2048, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_3 :
    m9t04_04bbb_odBoxOk 5
      ⟨13249, 13262, 2048, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_4 :
    m9t04_04bbb_odBoxOk 5
      ⟨13262, 13275, 2048, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_5 :
    m9t04_04bbb_odBoxOk 5
      ⟨13275, 13288, 2048, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_6 :
    m9t04_04bbb_odBoxOk 5
      ⟨13288, 13301, 2048, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_7 :
    m9t04_04bbb_odBoxOk 5
      ⟨13301, 13314, 2048, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_8 :
    m9t04_04bbb_odBoxOk 5
      ⟨13314, 13327, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_9 :
    m9t04_04bbb_odBoxOk 5
      ⟨13327, 13340, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_10 :
    m9t04_04bbb_odBoxOk 5
      ⟨13340, 13353, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_11 :
    m9t04_04bbb_odBoxOk 5
      ⟨13353, 13366, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_12 :
    m9t04_04bbb_odBoxOk 5
      ⟨13366, 13379, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_13 :
    m9t04_04bbb_odBoxOk 5
      ⟨13379, 13392, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_14 :
    m9t04_04bbb_odBoxOk 5
      ⟨13392, 13405, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_15 :
    m9t04_04bbb_odBoxOk 5
      ⟨13405, 13418, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_16 :
    m9t04_04bbb_odBoxOk 5
      ⟨13418, 13431, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_17 :
    m9t04_04bbb_odBoxOk 5
      ⟨13431, 13444, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_18 :
    m9t04_04bbb_odBoxOk 5
      ⟨13444, 13457, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_19 :
    m9t04_04bbb_odBoxOk 5
      ⟨13457, 13470, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_20 :
    m9t04_04bbb_odBoxOk 5
      ⟨13470, 13483, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_21 :
    m9t04_04bbb_odBoxOk 5
      ⟨13483, 13509, 2048, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_22 :
    m9t04_04bbb_odBoxOk 5
      ⟨13509, 13535, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_23 :
    m9t04_04bbb_odBoxOk 5
      ⟨13535, 13561, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_24 :
    m9t04_04bbb_odBoxOk 5
      ⟨27122, 27161, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g0_25 :
    m9t04_04bbb_odBoxOk 5
      ⟨27161, 27200, 4096, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbb_od5_g0_boxes : List OddFastBox :=
  [⟨6592, 6605, 1024, 42, 14, 1, true⟩, ⟨6605, 6618, 1024, 42, 15, 1, true⟩,
   ⟨13236, 13249, 2048, 48, 14, 1, true⟩, ⟨13249, 13262, 2048, 48, 14, 1, true⟩,
   ⟨13262, 13275, 2048, 48, 14, 1, true⟩, ⟨13275, 13288, 2048, 48, 14, 1, true⟩,
   ⟨13288, 13301, 2048, 48, 14, 1, true⟩, ⟨13301, 13314, 2048, 48, 14, 1, true⟩,
   ⟨13314, 13327, 2048, 48, 16, 1, false⟩, ⟨13327, 13340, 2048, 48, 16, 1, false⟩,
   ⟨13340, 13353, 2048, 48, 16, 1, false⟩, ⟨13353, 13366, 2048, 48, 15, 1, false⟩,
   ⟨13366, 13379, 2048, 48, 14, 1, false⟩, ⟨13379, 13392, 2048, 48, 14, 1, false⟩,
   ⟨13392, 13405, 2048, 48, 14, 1, false⟩, ⟨13405, 13418, 2048, 48, 14, 1, false⟩,
   ⟨13418, 13431, 2048, 48, 14, 1, false⟩, ⟨13431, 13444, 2048, 48, 14, 1, false⟩,
   ⟨13444, 13457, 2048, 48, 13, 1, false⟩, ⟨13457, 13470, 2048, 48, 13, 1, false⟩,
   ⟨13470, 13483, 2048, 48, 13, 1, false⟩, ⟨13483, 13509, 2048, 42, 16, 1, false⟩,
   ⟨13509, 13535, 2048, 42, 14, 1, false⟩, ⟨13535, 13561, 2048, 42, 14, 1, false⟩,
   ⟨27122, 27161, 4096, 42, 13, 1, false⟩, ⟨27161, 27200, 4096, 42, 12, 1, false⟩]
private theorem m9t04_04bbb_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbb_pPos m9t04_04bbb_pNeg m9t04_04bbb_pPosCol m9t04_04bbb_pNegCol
      2067 2068 5561 5562 4000 5 48 1 27200 4096 6592 1024 m9t04_04bbb_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g0_25 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbb_od5_g0 :
    OnRect 2067 2068 5561 5562 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbb_alpha 48 1 5
        6592 1024 27200 4096) :=
  m9t04_04bbb_gOddSeg 5 6592 1024 (by decide) 27200 4096 (by decide)
    m9t04_04bbb_od5_g0_boxes rfl m9t04_04bbb_od5_g0_ok

private theorem m9t04_04bbb_od5_g1_0 :
    m9t04_04bbb_odBoxOk 5
      ⟨6959, 6975, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_1 :
    m9t04_04bbb_odBoxOk 5
      ⟨6975, 6983, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_2 :
    m9t04_04bbb_odBoxOk 5
      ⟨6983, 6991, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_3 :
    m9t04_04bbb_odBoxOk 5
      ⟨6991, 6999, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_4 :
    m9t04_04bbb_odBoxOk 5
      ⟨6999, 7007, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_5 :
    m9t04_04bbb_odBoxOk 5
      ⟨7007, 7015, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_6 :
    m9t04_04bbb_odBoxOk 5
      ⟨7015, 7023, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_7 :
    m9t04_04bbb_odBoxOk 5
      ⟨7023, 7031, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_8 :
    m9t04_04bbb_odBoxOk 5
      ⟨7031, 7039, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_9 :
    m9t04_04bbb_odBoxOk 5
      ⟨7039, 7047, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_10 :
    m9t04_04bbb_odBoxOk 5
      ⟨7047, 7055, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_11 :
    m9t04_04bbb_odBoxOk 5
      ⟨7055, 7063, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_12 :
    m9t04_04bbb_odBoxOk 5
      ⟨7063, 7071, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_13 :
    m9t04_04bbb_odBoxOk 5
      ⟨7071, 7079, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_14 :
    m9t04_04bbb_odBoxOk 5
      ⟨7079, 7087, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_15 :
    m9t04_04bbb_odBoxOk 5
      ⟨7087, 7095, 1024, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_16 :
    m9t04_04bbb_odBoxOk 5
      ⟨7095, 7099, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_17 :
    m9t04_04bbb_odBoxOk 5
      ⟨7099, 7103, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_18 :
    m9t04_04bbb_odBoxOk 5
      ⟨7103, 7107, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_19 :
    m9t04_04bbb_odBoxOk 5
      ⟨7107, 7111, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_20 :
    m9t04_04bbb_odBoxOk 5
      ⟨7111, 7115, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_21 :
    m9t04_04bbb_odBoxOk 5
      ⟨7115, 7119, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_22 :
    m9t04_04bbb_odBoxOk 5
      ⟨7119, 7123, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_23 :
    m9t04_04bbb_odBoxOk 5
      ⟨7123, 7127, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_24 :
    m9t04_04bbb_odBoxOk 5
      ⟨7127, 7135, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_25 :
    m9t04_04bbb_odBoxOk 5
      ⟨7135, 7143, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_26 :
    m9t04_04bbb_odBoxOk 5
      ⟨7143, 7151, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_27 :
    m9t04_04bbb_odBoxOk 5
      ⟨7151, 7159, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_28 :
    m9t04_04bbb_odBoxOk 5
      ⟨7159, 7167, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_29 :
    m9t04_04bbb_odBoxOk 5
      ⟨7167, 7175, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_30 :
    m9t04_04bbb_odBoxOk 5
      ⟨7175, 7183, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_31 :
    m9t04_04bbb_odBoxOk 5
      ⟨7183, 7191, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_32 :
    m9t04_04bbb_odBoxOk 5
      ⟨7191, 7207, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od5_g1_33 :
    m9t04_04bbb_odBoxOk 5
      ⟨7207, 7215, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbb_od5_g1_boxes : List OddFastBox :=
  [⟨6959, 6975, 1024, 42, 14, 1, false⟩, ⟨6975, 6983, 1024, 42, 12, 1, false⟩,
   ⟨6983, 6991, 1024, 42, 12, 1, false⟩, ⟨6991, 6999, 1024, 42, 12, 1, false⟩,
   ⟨6999, 7007, 1024, 42, 12, 1, false⟩, ⟨7007, 7015, 1024, 42, 12, 1, false⟩,
   ⟨7015, 7023, 1024, 42, 13, 1, false⟩, ⟨7023, 7031, 1024, 42, 13, 1, false⟩,
   ⟨7031, 7039, 1024, 42, 13, 1, false⟩, ⟨7039, 7047, 1024, 42, 13, 1, false⟩,
   ⟨7047, 7055, 1024, 42, 14, 1, false⟩, ⟨7055, 7063, 1024, 42, 14, 1, false⟩,
   ⟨7063, 7071, 1024, 42, 14, 1, false⟩, ⟨7071, 7079, 1024, 42, 14, 1, false⟩,
   ⟨7079, 7087, 1024, 42, 15, 1, false⟩, ⟨7087, 7095, 1024, 42, 17, 1, false⟩,
   ⟨7095, 7099, 1024, 48, 14, 1, false⟩, ⟨7099, 7103, 1024, 48, 14, 1, false⟩,
   ⟨7103, 7107, 1024, 48, 14, 1, false⟩, ⟨7107, 7111, 1024, 48, 14, 1, false⟩,
   ⟨7111, 7115, 1024, 48, 14, 1, false⟩, ⟨7115, 7119, 1024, 48, 14, 1, false⟩,
   ⟨7119, 7123, 1024, 48, 14, 1, false⟩, ⟨7123, 7127, 1024, 48, 14, 1, false⟩,
   ⟨7127, 7135, 1024, 42, 16, 1, false⟩, ⟨7135, 7143, 1024, 42, 15, 1, false⟩,
   ⟨7143, 7151, 1024, 42, 14, 1, false⟩, ⟨7151, 7159, 1024, 42, 14, 1, false⟩,
   ⟨7159, 7167, 1024, 42, 13, 1, false⟩, ⟨7167, 7175, 1024, 42, 13, 1, false⟩,
   ⟨7175, 7183, 1024, 41, 13, 1, false⟩, ⟨7183, 7191, 1024, 41, 12, 1, false⟩,
   ⟨7191, 7207, 1024, 41, 15, 1, false⟩, ⟨7207, 7215, 1024, 41, 12, 1, false⟩]
private theorem m9t04_04bbb_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbb_pPos m9t04_04bbb_pNeg m9t04_04bbb_pPosCol m9t04_04bbb_pNegCol
      2067 2068 5561 5562 4000 5 48 1 7215 1024 6959 1024 m9t04_04bbb_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od5_g1_33 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbb_od5_g1 :
    OnRect 2067 2068 5561 5562 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbb_alpha 48 1 5
        6959 1024 7215 1024) :=
  m9t04_04bbb_gOddSeg 5 6959 1024 (by decide) 7215 1024 (by decide)
    m9t04_04bbb_od5_g1_boxes rfl m9t04_04bbb_od5_g1_ok

private theorem m9t04_04bbb_od6_g0_0 :
    m9t04_04bbb_odBoxOk 6
      ⟨4023, 4026, 512, 47, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od6_g0_1 :
    m9t04_04bbb_odBoxOk 6
      ⟨4026, 4029, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od6_g0_2 :
    m9t04_04bbb_odBoxOk 6
      ⟨4029, 4032, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od6_g0_3 :
    m9t04_04bbb_odBoxOk 6
      ⟨4032, 4035, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od6_g0_4 :
    m9t04_04bbb_odBoxOk 6
      ⟨4035, 4038, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od6_g0_5 :
    m9t04_04bbb_odBoxOk 6
      ⟨4038, 4041, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od6_g0_6 :
    m9t04_04bbb_odBoxOk 6
      ⟨4041, 4047, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbb_od6_g0_boxes : List OddFastBox :=
  [⟨4023, 4026, 512, 47, 12, 1, false⟩, ⟨4026, 4029, 512, 47, 13, 1, false⟩,
   ⟨4029, 4032, 512, 47, 13, 1, false⟩, ⟨4032, 4035, 512, 47, 13, 1, false⟩,
   ⟨4035, 4038, 512, 47, 13, 1, false⟩, ⟨4038, 4041, 512, 47, 13, 1, false⟩,
   ⟨4041, 4047, 512, 41, 13, 1, false⟩]
private theorem m9t04_04bbb_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbb_pPos m9t04_04bbb_pNeg m9t04_04bbb_pPosCol m9t04_04bbb_pNegCol
      2067 2068 5561 5562 4000 6 48 1 4047 512 4023 512 m9t04_04bbb_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od6_g0_6 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbb_od6_g0 :
    OnRect 2067 2068 5561 5562 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbb_alpha 48 1 6
        4023 512 4047 512) :=
  m9t04_04bbb_gOddSeg 6 4023 512 (by decide) 4047 512 (by decide)
    m9t04_04bbb_od6_g0_boxes rfl m9t04_04bbb_od6_g0_ok

private theorem m9t04_04bbb_od7_g0_0 :
    m9t04_04bbb_odBoxOk 7
      ⟨9049, 9065, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od7_g0_1 :
    m9t04_04bbb_odBoxOk 7
      ⟨9065, 9081, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbb_od7_g0_boxes : List OddFastBox :=
  [⟨9049, 9065, 1024, 40, 12, 1, false⟩, ⟨9065, 9081, 1024, 40, 12, 1, false⟩]
private theorem m9t04_04bbb_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbb_pPos m9t04_04bbb_pNeg m9t04_04bbb_pPosCol m9t04_04bbb_pNegCol
      2067 2068 5561 5562 4000 7 48 1 9081 1024 9049 1024 m9t04_04bbb_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od7_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbb_od7_g0 :
    OnRect 2067 2068 5561 5562 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbb_alpha 48 1 7
        9049 1024 9081 1024) :=
  m9t04_04bbb_gOddSeg 7 9049 1024 (by decide) 9081 1024 (by decide)
    m9t04_04bbb_od7_g0_boxes rfl m9t04_04bbb_od7_g0_ok

private theorem m9t04_04bbb_od8_g0_0 :
    m9t04_04bbb_odBoxOk 8
      ⟨10389, 10401, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od8_g0_1 :
    m9t04_04bbb_odBoxOk 8
      ⟨10401, 10413, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od8_g0_2 :
    m9t04_04bbb_odBoxOk 8
      ⟨10413, 10425, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbb_od8_g0_3 :
    m9t04_04bbb_odBoxOk 8
      ⟨10425, 10437, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbb_od8_g0_boxes : List OddFastBox :=
  [⟨10389, 10401, 1024, 38, 12, 1, false⟩, ⟨10401, 10413, 1024, 38, 12, 1, false⟩,
   ⟨10413, 10425, 1024, 38, 12, 1, false⟩, ⟨10425, 10437, 1024, 38, 11, 1, false⟩]
private theorem m9t04_04bbb_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbb_pPos m9t04_04bbb_pNeg m9t04_04bbb_pPosCol m9t04_04bbb_pNegCol
      2067 2068 5561 5562 4000 8 48 1 10437 1024 10389 1024 m9t04_04bbb_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbb_od8_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbb_od8_g0 :
    OnRect 2067 2068 5561 5562 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbb_alpha 48 1 8
        10389 1024 10437 1024) :=
  m9t04_04bbb_gOddSeg 8 10389 1024 (by decide) 10437 1024 (by decide)
    m9t04_04bbb_od8_g0_boxes rfl m9t04_04bbb_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
