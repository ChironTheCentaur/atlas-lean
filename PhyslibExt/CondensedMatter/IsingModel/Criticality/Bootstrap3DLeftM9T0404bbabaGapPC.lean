/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0404bbabaCore

/-!
# Tile-level gap boxes for `m9t04_04bbaba` (windows the parent `pcp006` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t04_04bbaba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t04_04bbaba_m11 m9t04_04bbaba_m12
        m9t04_04bbaba_m22
      m9t04_04bbaba_m11Col m9t04_04bbaba_m12Col m9t04_04bbaba_m22Col
      m9t04_04bbaba_hsI m9t04_04bbaba_hσI m9t04_04bbaba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4135 4136 11120 11121 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbaba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t04_04bbaba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t04_04bbaba_m11 m9t04_04bbaba_m12 m9t04_04bbaba_m22
    m9t04_04bbaba_m11Col m9t04_04bbaba_m12Col m9t04_04bbaba_m22Col
    (by decide) (by decide) (by decide) m9t04_04bbaba_mat_ok
    m9t04_04bbaba_m11Col_ok m9t04_04bbaba_m12Col_ok m9t04_04bbaba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t04_04bbaba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t04_04bbaba_pPos m9t04_04bbaba_pNeg
      m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4135 4136 11120 11121 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbaba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t04_04bbaba_δ0I.Mem s35_scale
      (((11120 + 11121 - (4135 + 4136) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t04_04bbaba_hδI.Mem s35_scale
      (((11121 - 11120 + (4136 - 4135) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t04_04bbaba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t04_04bbaba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t04_04bbaba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t04_04bbaba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide)
      m9t04_04bbaba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t04_04bbaba_psi_ok
    m9t04_04bbaba_pPosCol_ok m9t04_04bbaba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t04_04bbaba_ev2_g0_0 :
    m9t04_04bbaba_evBoxOk 2
      ⟨1536, 1537, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_ev2_g0_1 :
    m9t04_04bbaba_evBoxOk 2
      ⟨1537, 1539, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_ev2_g0_2 :
    m9t04_04bbaba_evBoxOk 2
      ⟨1539, 1543, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_ev2_g0_3 :
    m9t04_04bbaba_evBoxOk 2
      ⟨1543, 1544, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private def m9t04_04bbaba_ev2_g0_boxes : List EvenFastBox :=
  [⟨1536, 1537, 512, 27, 8, 1⟩, ⟨1537, 1539, 512, 27, 7, 1⟩, ⟨1539, 1543, 512, 23, 6, 1⟩,
   ⟨1543, 1544, 512, 27, 6, 1⟩]
private theorem m9t04_04bbaba_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_m11 m9t04_04bbaba_m12 m9t04_04bbaba_m22
      m9t04_04bbaba_m11Col m9t04_04bbaba_m12Col m9t04_04bbaba_m22Col
      m9t04_04bbaba_hsI m9t04_04bbaba_hσI m9t04_04bbaba_heI
      2 48 1 1544 512 1536 512 m9t04_04bbaba_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9t04_04bbaba_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t04_04bbaba_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t04_04bbaba_ev2_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t04_04bbaba_ev2_g0_3 <|
  checkEvenSegFast_nil (by decide)

private theorem m9t04_04bbaba_ev2_g0 :
    OnRect 4135 4136 11120 11121 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbaba_alpha 48 1 2
        1536 512 1544 512) :=
  m9t04_04bbaba_gEvenSeg 2 1536 512 (by decide) 1544 512 (by decide)
    m9t04_04bbaba_ev2_g0_boxes rfl m9t04_04bbaba_ev2_g0_ok

private theorem m9t04_04bbaba_ev4_g0_0 :
    m9t04_04bbaba_evBoxOk 4
      ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_ev4_g0_1 :
    m9t04_04bbaba_evBoxOk 4
      ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_ev4_g0_2 :
    m9t04_04bbaba_evBoxOk 4
      ⟨1283, 1284, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private def m9t04_04bbaba_ev4_g0_boxes : List EvenFastBox :=
  [⟨1280, 1281, 256, 26, 7, 1⟩, ⟨1281, 1283, 256, 22, 6, 1⟩, ⟨1283, 1284, 256, 26, 6, 1⟩]
private theorem m9t04_04bbaba_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_m11 m9t04_04bbaba_m12 m9t04_04bbaba_m22
      m9t04_04bbaba_m11Col m9t04_04bbaba_m12Col m9t04_04bbaba_m22Col
      m9t04_04bbaba_hsI m9t04_04bbaba_hσI m9t04_04bbaba_heI
      4 48 1 1284 256 1280 256 m9t04_04bbaba_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9t04_04bbaba_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t04_04bbaba_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t04_04bbaba_ev4_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m9t04_04bbaba_ev4_g0 :
    OnRect 4135 4136 11120 11121 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbaba_alpha 48 1 4
        1280 256 1284 256) :=
  m9t04_04bbaba_gEvenSeg 4 1280 256 (by decide) 1284 256 (by decide)
    m9t04_04bbaba_ev4_g0_boxes rfl m9t04_04bbaba_ev4_g0_ok

private theorem m9t04_04bbaba_od0_g0_0 :
    m9t04_04bbaba_odBoxOk 0
      ⟨6815, 6825, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od0_g0_1 :
    m9t04_04bbaba_odBoxOk 0
      ⟨6825, 6835, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od0_g0_2 :
    m9t04_04bbaba_odBoxOk 0
      ⟨6835, 6845, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od0_g0_3 :
    m9t04_04bbaba_odBoxOk 0
      ⟨6845, 6855, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od0_g0_4 :
    m9t04_04bbaba_odBoxOk 0
      ⟨6855, 6865, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od0_g0_5 :
    m9t04_04bbaba_odBoxOk 0
      ⟨6865, 6875, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od0_g0_6 :
    m9t04_04bbaba_odBoxOk 0
      ⟨6875, 6885, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od0_g0_7 :
    m9t04_04bbaba_odBoxOk 0
      ⟨6885, 6895, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbaba_od0_g0_boxes : List OddFastBox :=
  [⟨6815, 6825, 1024, 42, 12, 1, false⟩, ⟨6825, 6835, 1024, 42, 13, 1, false⟩,
   ⟨6835, 6845, 1024, 42, 13, 1, false⟩, ⟨6845, 6855, 1024, 42, 13, 1, false⟩,
   ⟨6855, 6865, 1024, 42, 13, 1, false⟩, ⟨6865, 6875, 1024, 42, 13, 1, false⟩,
   ⟨6875, 6885, 1024, 42, 13, 1, false⟩, ⟨6885, 6895, 1024, 42, 12, 1, false⟩]
private theorem m9t04_04bbaba_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 0 48 1 6895 1024 6815 1024 m9t04_04bbaba_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od0_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od0_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od0_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od0_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od0_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbaba_od0_g0 :
    OnRect 4135 4136 11120 11121 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbaba_alpha 48 1 0
        6815 1024 6895 1024) :=
  m9t04_04bbaba_gOddSeg 0 6815 1024 (by decide) 6895 1024 (by decide)
    m9t04_04bbaba_od0_g0_boxes rfl m9t04_04bbaba_od0_g0_ok

private theorem m9t04_04bbaba_od2_g0_0 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4024, 4037, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_1 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4037, 4050, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_2 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4050, 4063, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_3 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4063, 4076, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_4 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4076, 4089, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_5 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4089, 4102, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_6 :
    m9t04_04bbaba_odBoxOk 2
      ⟨8204, 8217, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_7 :
    m9t04_04bbaba_odBoxOk 2
      ⟨8217, 8230, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_8 :
    m9t04_04bbaba_odBoxOk 2
      ⟨8230, 8243, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_9 :
    m9t04_04bbaba_odBoxOk 2
      ⟨8243, 8256, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_10 :
    m9t04_04bbaba_odBoxOk 2
      ⟨8256, 8269, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_11 :
    m9t04_04bbaba_odBoxOk 2
      ⟨8269, 8282, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_12 :
    m9t04_04bbaba_odBoxOk 2
      ⟨8282, 8295, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_13 :
    m9t04_04bbaba_odBoxOk 2
      ⟨8295, 8308, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_14 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16616, 16629, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_15 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16629, 16642, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_16 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16642, 16655, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_17 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16655, 16668, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_18 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16668, 16681, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_19 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16681, 16694, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_20 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16694, 16707, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_21 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16707, 16720, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_22 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16720, 16733, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_23 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16733, 16746, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_24 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16746, 16759, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_25 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16759, 16772, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_26 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16772, 16785, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_27 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16785, 16798, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_28 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16798, 16811, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_29 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16811, 16824, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_30 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16824, 16837, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_31 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16837, 16863, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_32 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16863, 16889, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_33 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16889, 16915, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_34 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16915, 16941, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_35 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16941, 16967, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_36 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16967, 16993, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_37 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16993, 17019, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_38 :
    m9t04_04bbaba_odBoxOk 2
      ⟨17019, 17045, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_39 :
    m9t04_04bbaba_odBoxOk 2
      ⟨17045, 17097, 4096, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_40 :
    m9t04_04bbaba_odBoxOk 2
      ⟨17097, 17149, 4096, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_41 :
    m9t04_04bbaba_odBoxOk 2
      ⟨17149, 17201, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_42 :
    m9t04_04bbaba_odBoxOk 2
      ⟨17201, 17253, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_43 :
    m9t04_04bbaba_odBoxOk 2
      ⟨17253, 17305, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_44 :
    m9t04_04bbaba_odBoxOk 2
      ⟨17305, 17357, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_45 :
    m9t04_04bbaba_odBoxOk 2
      ⟨17357, 17409, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_46 :
    m9t04_04bbaba_odBoxOk 2
      ⟨17409, 17461, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_47 :
    m9t04_04bbaba_odBoxOk 2
      ⟨17461, 17513, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_48 :
    m9t04_04bbaba_odBoxOk 2
      ⟨17513, 17565, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_49 :
    m9t04_04bbaba_odBoxOk 2
      ⟨17565, 17617, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_50 :
    m9t04_04bbaba_odBoxOk 2
      ⟨17617, 17669, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g0_51 :
    m9t04_04bbaba_odBoxOk 2
      ⟨17669, 17760, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbaba_od2_g0_boxes : List OddFastBox :=
  [⟨4024, 4037, 1024, 45, 13, 1, false⟩, ⟨4037, 4050, 1024, 45, 13, 1, false⟩,
   ⟨4050, 4063, 1024, 45, 13, 1, false⟩, ⟨4063, 4076, 1024, 45, 14, 1, false⟩,
   ⟨4076, 4089, 1024, 45, 14, 1, false⟩, ⟨4089, 4102, 1024, 45, 15, 1, false⟩,
   ⟨8204, 8217, 2048, 50, 13, 1, false⟩, ⟨8217, 8230, 2048, 50, 14, 1, false⟩,
   ⟨8230, 8243, 2048, 50, 14, 1, false⟩, ⟨8243, 8256, 2048, 50, 14, 1, false⟩,
   ⟨8256, 8269, 2048, 50, 15, 1, false⟩, ⟨8269, 8282, 2048, 50, 15, 1, false⟩,
   ⟨8282, 8295, 2048, 50, 15, 1, false⟩, ⟨8295, 8308, 2048, 50, 16, 1, false⟩,
   ⟨16616, 16629, 4096, 50, 15, 1, false⟩, ⟨16629, 16642, 4096, 50, 15, 1, false⟩,
   ⟨16642, 16655, 4096, 50, 15, 1, false⟩, ⟨16655, 16668, 4096, 50, 15, 1, false⟩,
   ⟨16668, 16681, 4096, 50, 16, 1, false⟩, ⟨16681, 16694, 4096, 50, 17, 1, false⟩,
   ⟨16694, 16707, 4096, 50, 17, 1, false⟩, ⟨16707, 16720, 4096, 50, 17, 1, false⟩,
   ⟨16720, 16733, 4096, 50, 17, 1, false⟩, ⟨16733, 16746, 4096, 50, 17, 1, false⟩,
   ⟨16746, 16759, 4096, 50, 17, 1, false⟩, ⟨16759, 16772, 4096, 50, 17, 1, false⟩,
   ⟨16772, 16785, 4096, 50, 16, 1, false⟩, ⟨16785, 16798, 4096, 50, 16, 1, false⟩,
   ⟨16798, 16811, 4096, 50, 15, 1, false⟩, ⟨16811, 16824, 4096, 50, 15, 1, false⟩,
   ⟨16824, 16837, 4096, 50, 15, 1, false⟩, ⟨16837, 16863, 4096, 50, 17, 1, false⟩,
   ⟨16863, 16889, 4096, 50, 15, 1, false⟩, ⟨16889, 16915, 4096, 50, 15, 1, false⟩,
   ⟨16915, 16941, 4096, 50, 15, 1, false⟩, ⟨16941, 16967, 4096, 50, 15, 1, false⟩,
   ⟨16967, 16993, 4096, 50, 14, 1, false⟩, ⟨16993, 17019, 4096, 50, 14, 1, false⟩,
   ⟨17019, 17045, 4096, 50, 14, 1, false⟩, ⟨17045, 17097, 4096, 44, 16, 1, false⟩,
   ⟨17097, 17149, 4096, 44, 15, 1, false⟩, ⟨17149, 17201, 4096, 44, 14, 1, false⟩,
   ⟨17201, 17253, 4096, 44, 14, 1, false⟩, ⟨17253, 17305, 4096, 44, 13, 1, false⟩,
   ⟨17305, 17357, 4096, 44, 13, 1, false⟩, ⟨17357, 17409, 4096, 44, 13, 1, false⟩,
   ⟨17409, 17461, 4096, 44, 13, 1, false⟩, ⟨17461, 17513, 4096, 44, 13, 1, false⟩,
   ⟨17513, 17565, 4096, 44, 13, 1, false⟩, ⟨17565, 17617, 4096, 44, 13, 1, false⟩,
   ⟨17617, 17669, 4096, 44, 13, 1, false⟩, ⟨17669, 17760, 4096, 44, 14, 1, false⟩]
private theorem m9t04_04bbaba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 2 48 1 17760 4096 4024 1024 m9t04_04bbaba_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g0_51 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbaba_od2_g0 :
    OnRect 4135 4136 11120 11121 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbaba_alpha 48 1 2
        4024 1024 17760 4096) :=
  m9t04_04bbaba_gOddSeg 2 4024 1024 (by decide) 17760 4096 (by decide)
    m9t04_04bbaba_od2_g0_boxes rfl m9t04_04bbaba_od2_g0_ok

private theorem m9t04_04bbaba_od2_g1_0 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5314, 5329, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_1 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5329, 5344, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_2 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5344, 5359, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_3 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5359, 5374, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_4 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5374, 5389, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_5 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5389, 5404, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_6 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5404, 5419, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_7 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5419, 5434, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_8 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5434, 5449, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_9 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5449, 5464, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_10 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5464, 5479, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_11 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5479, 5494, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_12 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5494, 5509, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_13 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5509, 5524, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_14 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5524, 5539, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_15 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5539, 5554, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_16 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5554, 5569, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_17 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5569, 5584, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_18 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5584, 5599, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_19 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5599, 5614, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_20 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5614, 5629, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_21 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5629, 5644, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_22 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5644, 5659, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_23 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5659, 5674, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_24 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5674, 5689, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_25 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5689, 5704, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_26 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5704, 5719, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_27 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5719, 5734, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_28 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5734, 5749, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_29 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5749, 5764, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_30 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5764, 5779, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_g1_31 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5779, 5794, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbaba_od2_g1_boxes : List OddFastBox :=
  [⟨5314, 5329, 1024, 43, 13, 1, false⟩, ⟨5329, 5344, 1024, 43, 13, 1, false⟩,
   ⟨5344, 5359, 1024, 43, 13, 1, false⟩, ⟨5359, 5374, 1024, 43, 13, 1, false⟩,
   ⟨5374, 5389, 1024, 43, 13, 1, false⟩, ⟨5389, 5404, 1024, 43, 13, 1, false⟩,
   ⟨5404, 5419, 1024, 43, 13, 1, false⟩, ⟨5419, 5434, 1024, 43, 13, 1, false⟩,
   ⟨5434, 5449, 1024, 43, 13, 1, false⟩, ⟨5449, 5464, 1024, 43, 13, 1, false⟩,
   ⟨5464, 5479, 1024, 43, 13, 1, false⟩, ⟨5479, 5494, 1024, 43, 13, 1, false⟩,
   ⟨5494, 5509, 1024, 43, 13, 1, false⟩, ⟨5509, 5524, 1024, 43, 13, 1, false⟩,
   ⟨5524, 5539, 1024, 43, 14, 1, false⟩, ⟨5539, 5554, 1024, 43, 14, 1, false⟩,
   ⟨5554, 5569, 1024, 43, 14, 1, false⟩, ⟨5569, 5584, 1024, 43, 14, 1, false⟩,
   ⟨5584, 5599, 1024, 43, 14, 1, false⟩, ⟨5599, 5614, 1024, 43, 14, 1, false⟩,
   ⟨5614, 5629, 1024, 43, 14, 1, false⟩, ⟨5629, 5644, 1024, 43, 13, 1, false⟩,
   ⟨5644, 5659, 1024, 43, 13, 1, false⟩, ⟨5659, 5674, 1024, 43, 13, 1, false⟩,
   ⟨5674, 5689, 1024, 43, 13, 1, false⟩, ⟨5689, 5704, 1024, 43, 13, 1, false⟩,
   ⟨5704, 5719, 1024, 43, 13, 1, false⟩, ⟨5719, 5734, 1024, 43, 13, 1, false⟩,
   ⟨5734, 5749, 1024, 43, 13, 1, false⟩, ⟨5749, 5764, 1024, 43, 13, 1, false⟩,
   ⟨5764, 5779, 1024, 43, 13, 1, false⟩, ⟨5779, 5794, 1024, 43, 12, 1, false⟩]
private theorem m9t04_04bbaba_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 2 48 1 5794 1024 5314 1024 m9t04_04bbaba_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od2_g1_31 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbaba_od2_g1 :
    OnRect 4135 4136 11120 11121 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbaba_alpha 48 1 2
        5314 1024 5794 1024) :=
  m9t04_04bbaba_gOddSeg 2 5314 1024 (by decide) 5794 1024 (by decide)
    m9t04_04bbaba_od2_g1_boxes rfl m9t04_04bbaba_od2_g1_ok

private theorem m9t04_04bbaba_od3_g0_0 :
    m9t04_04bbaba_odBoxOk 3
      ⟨9222, 9239, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_1 :
    m9t04_04bbaba_odBoxOk 3
      ⟨9239, 9256, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_2 :
    m9t04_04bbaba_odBoxOk 3
      ⟨9256, 9273, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_3 :
    m9t04_04bbaba_odBoxOk 3
      ⟨9273, 9290, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_4 :
    m9t04_04bbaba_odBoxOk 3
      ⟨9290, 9307, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_5 :
    m9t04_04bbaba_odBoxOk 3
      ⟨9307, 9324, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_6 :
    m9t04_04bbaba_odBoxOk 3
      ⟨9324, 9341, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_7 :
    m9t04_04bbaba_odBoxOk 3
      ⟨9341, 9358, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_8 :
    m9t04_04bbaba_odBoxOk 3
      ⟨9358, 9375, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_9 :
    m9t04_04bbaba_odBoxOk 3
      ⟨18750, 18767, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_10 :
    m9t04_04bbaba_odBoxOk 3
      ⟨18767, 18784, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_11 :
    m9t04_04bbaba_odBoxOk 3
      ⟨18784, 18801, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_12 :
    m9t04_04bbaba_odBoxOk 3
      ⟨18801, 18818, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_13 :
    m9t04_04bbaba_odBoxOk 3
      ⟨18818, 18835, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_14 :
    m9t04_04bbaba_odBoxOk 3
      ⟨18835, 18852, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_15 :
    m9t04_04bbaba_odBoxOk 3
      ⟨18852, 18869, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_16 :
    m9t04_04bbaba_odBoxOk 3
      ⟨37738, 37755, 8192, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_17 :
    m9t04_04bbaba_odBoxOk 3
      ⟨37755, 37772, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_18 :
    m9t04_04bbaba_odBoxOk 3
      ⟨37772, 37789, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_19 :
    m9t04_04bbaba_odBoxOk 3
      ⟨37789, 37806, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_20 :
    m9t04_04bbaba_odBoxOk 3
      ⟨37806, 37823, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_21 :
    m9t04_04bbaba_odBoxOk 3
      ⟨37823, 37840, 8192, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_22 :
    m9t04_04bbaba_odBoxOk 3
      ⟨37840, 37857, 8192, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_23 :
    m9t04_04bbaba_odBoxOk 3
      ⟨75714, 75731, 16384, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_24 :
    m9t04_04bbaba_odBoxOk 3
      ⟨75731, 75748, 16384, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_25 :
    m9t04_04bbaba_odBoxOk 3
      ⟨75748, 75765, 16384, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_26 :
    m9t04_04bbaba_odBoxOk 3
      ⟨75765, 75782, 16384, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_27 :
    m9t04_04bbaba_odBoxOk 3
      ⟨75782, 75799, 16384, 50, 20, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_28 :
    m9t04_04bbaba_odBoxOk 3
      ⟨75799, 75816, 16384, 50, 20, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_29 :
    m9t04_04bbaba_odBoxOk 3
      ⟨75816, 75833, 16384, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_30 :
    m9t04_04bbaba_odBoxOk 3
      ⟨75833, 75850, 16384, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_31 :
    m9t04_04bbaba_odBoxOk 3
      ⟨75850, 75867, 16384, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_32 :
    m9t04_04bbaba_odBoxOk 3
      ⟨75867, 75884, 16384, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_33 :
    m9t04_04bbaba_odBoxOk 3
      ⟨37942, 37959, 8192, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_34 :
    m9t04_04bbaba_odBoxOk 3
      ⟨37959, 37976, 8192, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_35 :
    m9t04_04bbaba_odBoxOk 3
      ⟨37976, 37993, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_36 :
    m9t04_04bbaba_odBoxOk 3
      ⟨37993, 38010, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_37 :
    m9t04_04bbaba_odBoxOk 3
      ⟨38010, 38027, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_38 :
    m9t04_04bbaba_odBoxOk 3
      ⟨38027, 38061, 8192, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_39 :
    m9t04_04bbaba_odBoxOk 3
      ⟨38061, 38095, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_40 :
    m9t04_04bbaba_odBoxOk 3
      ⟨38095, 38129, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_41 :
    m9t04_04bbaba_odBoxOk 3
      ⟨38129, 38163, 8192, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_42 :
    m9t04_04bbaba_odBoxOk 3
      ⟨38163, 38197, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_43 :
    m9t04_04bbaba_odBoxOk 3
      ⟨38197, 38231, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_44 :
    m9t04_04bbaba_odBoxOk 3
      ⟨38231, 38265, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_45 :
    m9t04_04bbaba_odBoxOk 3
      ⟨38265, 38333, 8192, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_46 :
    m9t04_04bbaba_odBoxOk 3
      ⟨38333, 38401, 8192, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_47 :
    m9t04_04bbaba_odBoxOk 3
      ⟨38401, 38469, 8192, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_48 :
    m9t04_04bbaba_odBoxOk 3
      ⟨38469, 38537, 8192, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_49 :
    m9t04_04bbaba_odBoxOk 3
      ⟨38537, 38605, 8192, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_50 :
    m9t04_04bbaba_odBoxOk 3
      ⟨38605, 38673, 8192, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_51 :
    m9t04_04bbaba_odBoxOk 3
      ⟨38673, 38741, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_52 :
    m9t04_04bbaba_odBoxOk 3
      ⟨38741, 38809, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_53 :
    m9t04_04bbaba_odBoxOk 3
      ⟨38809, 38877, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_54 :
    m9t04_04bbaba_odBoxOk 3
      ⟨38877, 39013, 8192, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g0_55 :
    m9t04_04bbaba_odBoxOk 3
      ⟨39013, 39064, 8192, 50, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbaba_od3_g0_boxes : List OddFastBox :=
  [⟨9222, 9239, 2048, 44, 13, 1, false⟩, ⟨9239, 9256, 2048, 44, 13, 1, false⟩,
   ⟨9256, 9273, 2048, 44, 14, 1, false⟩, ⟨9273, 9290, 2048, 44, 14, 1, false⟩,
   ⟨9290, 9307, 2048, 44, 14, 1, false⟩, ⟨9307, 9324, 2048, 44, 14, 1, false⟩,
   ⟨9324, 9341, 2048, 44, 14, 1, false⟩, ⟨9341, 9358, 2048, 44, 15, 1, false⟩,
   ⟨9358, 9375, 2048, 44, 16, 1, false⟩, ⟨18750, 18767, 4096, 50, 14, 1, false⟩,
   ⟨18767, 18784, 4096, 50, 14, 1, false⟩, ⟨18784, 18801, 4096, 50, 14, 1, false⟩,
   ⟨18801, 18818, 4096, 50, 14, 1, false⟩, ⟨18818, 18835, 4096, 50, 15, 1, false⟩,
   ⟨18835, 18852, 4096, 50, 16, 1, false⟩, ⟨18852, 18869, 4096, 50, 16, 1, false⟩,
   ⟨37738, 37755, 8192, 50, 15, 1, false⟩, ⟨37755, 37772, 8192, 50, 16, 1, false⟩,
   ⟨37772, 37789, 8192, 50, 16, 1, false⟩, ⟨37789, 37806, 8192, 50, 16, 1, false⟩,
   ⟨37806, 37823, 8192, 50, 16, 1, false⟩, ⟨37823, 37840, 8192, 50, 17, 1, false⟩,
   ⟨37840, 37857, 8192, 50, 19, 1, false⟩, ⟨75714, 75731, 16384, 50, 17, 1, false⟩,
   ⟨75731, 75748, 16384, 50, 18, 1, false⟩, ⟨75748, 75765, 16384, 50, 18, 1, false⟩,
   ⟨75765, 75782, 16384, 50, 19, 1, false⟩, ⟨75782, 75799, 16384, 50, 20, 1, false⟩,
   ⟨75799, 75816, 16384, 50, 20, 1, false⟩, ⟨75816, 75833, 16384, 50, 19, 1, false⟩,
   ⟨75833, 75850, 16384, 50, 18, 1, false⟩, ⟨75850, 75867, 16384, 50, 18, 1, false⟩,
   ⟨75867, 75884, 16384, 50, 17, 1, false⟩, ⟨37942, 37959, 8192, 50, 18, 1, false⟩,
   ⟨37959, 37976, 8192, 50, 17, 1, false⟩, ⟨37976, 37993, 8192, 50, 16, 1, false⟩,
   ⟨37993, 38010, 8192, 50, 16, 1, false⟩, ⟨38010, 38027, 8192, 50, 16, 1, false⟩,
   ⟨38027, 38061, 8192, 50, 18, 1, false⟩, ⟨38061, 38095, 8192, 50, 16, 1, false⟩,
   ⟨38095, 38129, 8192, 50, 16, 1, false⟩, ⟨38129, 38163, 8192, 50, 15, 1, false⟩,
   ⟨38163, 38197, 8192, 50, 14, 1, false⟩, ⟨38197, 38231, 8192, 50, 14, 1, false⟩,
   ⟨38231, 38265, 8192, 50, 14, 1, false⟩, ⟨38265, 38333, 8192, 44, 16, 1, false⟩,
   ⟨38333, 38401, 8192, 44, 15, 1, false⟩, ⟨38401, 38469, 8192, 44, 14, 1, false⟩,
   ⟨38469, 38537, 8192, 44, 14, 1, false⟩, ⟨38537, 38605, 8192, 44, 14, 1, false⟩,
   ⟨38605, 38673, 8192, 44, 14, 1, false⟩, ⟨38673, 38741, 8192, 44, 13, 1, false⟩,
   ⟨38741, 38809, 8192, 44, 13, 1, false⟩, ⟨38809, 38877, 8192, 44, 13, 1, false⟩,
   ⟨38877, 39013, 8192, 44, 15, 1, false⟩, ⟨39013, 39064, 8192, 50, 12, 1, false⟩]
private theorem m9t04_04bbaba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 3 48 1 39064 8192 9222 2048 m9t04_04bbaba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g0_55 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbaba_od3_g0 :
    OnRect 4135 4136 11120 11121 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbaba_alpha 48 1 3
        9222 2048 39064 8192) :=
  m9t04_04bbaba_gOddSeg 3 9222 2048 (by decide) 39064 8192 (by decide)
    m9t04_04bbaba_od3_g0_boxes rfl m9t04_04bbaba_od3_g0_ok

private theorem m9t04_04bbaba_od3_g1_0 :
    m9t04_04bbaba_odBoxOk 3
      ⟨6089, 6109, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g1_1 :
    m9t04_04bbaba_odBoxOk 3
      ⟨6109, 6129, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g1_2 :
    m9t04_04bbaba_odBoxOk 3
      ⟨6129, 6149, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g1_3 :
    m9t04_04bbaba_odBoxOk 3
      ⟨6149, 6169, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g1_4 :
    m9t04_04bbaba_odBoxOk 3
      ⟨6169, 6189, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g1_5 :
    m9t04_04bbaba_odBoxOk 3
      ⟨6189, 6209, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g1_6 :
    m9t04_04bbaba_odBoxOk 3
      ⟨6209, 6229, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od3_g1_7 :
    m9t04_04bbaba_odBoxOk 3
      ⟨6229, 6249, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbaba_od3_g1_boxes : List OddFastBox :=
  [⟨6089, 6109, 1024, 43, 12, 1, false⟩, ⟨6109, 6129, 1024, 43, 12, 1, false⟩,
   ⟨6129, 6149, 1024, 43, 12, 1, false⟩, ⟨6149, 6169, 1024, 42, 12, 1, false⟩,
   ⟨6169, 6189, 1024, 42, 12, 1, false⟩, ⟨6189, 6209, 1024, 42, 12, 1, false⟩,
   ⟨6209, 6229, 1024, 42, 12, 1, false⟩, ⟨6229, 6249, 1024, 42, 12, 1, false⟩]
private theorem m9t04_04bbaba_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 3 48 1 6249 1024 6089 1024 m9t04_04bbaba_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od3_g1_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbaba_od3_g1 :
    OnRect 4135 4136 11120 11121 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbaba_alpha 48 1 3
        6089 1024 6249 1024) :=
  m9t04_04bbaba_gOddSeg 3 6089 1024 (by decide) 6249 1024 (by decide)
    m9t04_04bbaba_od3_g1_boxes rfl m9t04_04bbaba_od3_g1_ok

private theorem m9t04_04bbaba_od4_g0_0 :
    m9t04_04bbaba_odBoxOk 4
      ⟨320, 321, 64, 43, 14, 1, true⟩ = true := by
  decide +kernel
private def m9t04_04bbaba_od4_g0_boxes : List OddFastBox :=
  [⟨320, 321, 64, 43, 14, 1, true⟩]
private theorem m9t04_04bbaba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 4 48 1 321 64 320 64 m9t04_04bbaba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od4_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbaba_od4_g0 :
    OnRect 4135 4136 11120 11121 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbaba_alpha 48 1 4
        320 64 321 64) :=
  m9t04_04bbaba_gOddSeg 4 320 64 (by decide) 321 64 (by decide)
    m9t04_04bbaba_od4_g0_boxes rfl m9t04_04bbaba_od4_g0_ok

private theorem m9t04_04bbaba_od4_g1_0 :
    m9t04_04bbaba_odBoxOk 4
      ⟨6235, 6245, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od4_g1_1 :
    m9t04_04bbaba_odBoxOk 4
      ⟨6245, 6255, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od4_g1_2 :
    m9t04_04bbaba_odBoxOk 4
      ⟨6255, 6265, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od4_g1_3 :
    m9t04_04bbaba_odBoxOk 4
      ⟨6265, 6275, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od4_g1_4 :
    m9t04_04bbaba_odBoxOk 4
      ⟨6275, 6285, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od4_g1_5 :
    m9t04_04bbaba_odBoxOk 4
      ⟨6285, 6295, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od4_g1_6 :
    m9t04_04bbaba_odBoxOk 4
      ⟨6295, 6315, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbaba_od4_g1_boxes : List OddFastBox :=
  [⟨6235, 6245, 1024, 42, 12, 1, false⟩, ⟨6245, 6255, 1024, 42, 13, 1, false⟩,
   ⟨6255, 6265, 1024, 42, 13, 1, false⟩, ⟨6265, 6275, 1024, 42, 13, 1, false⟩,
   ⟨6275, 6285, 1024, 42, 13, 1, false⟩, ⟨6285, 6295, 1024, 42, 13, 1, false⟩,
   ⟨6295, 6315, 1024, 42, 15, 1, false⟩]
private theorem m9t04_04bbaba_od4_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 4 48 1 6315 1024 6235 1024 m9t04_04bbaba_od4_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od4_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od4_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od4_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od4_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od4_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od4_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od4_g1_6 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbaba_od4_g1 :
    OnRect 4135 4136 11120 11121 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbaba_alpha 48 1 4
        6235 1024 6315 1024) :=
  m9t04_04bbaba_gOddSeg 4 6235 1024 (by decide) 6315 1024 (by decide)
    m9t04_04bbaba_od4_g1_boxes rfl m9t04_04bbaba_od4_g1_ok

private theorem m9t04_04bbaba_od5_g0_0 :
    m9t04_04bbaba_odBoxOk 5
      ⟨6592, 6605, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_1 :
    m9t04_04bbaba_odBoxOk 5
      ⟨13210, 13223, 2048, 48, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_2 :
    m9t04_04bbaba_odBoxOk 5
      ⟨13223, 13236, 2048, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_3 :
    m9t04_04bbaba_odBoxOk 5
      ⟨13236, 13249, 2048, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_4 :
    m9t04_04bbaba_odBoxOk 5
      ⟨13249, 13262, 2048, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_5 :
    m9t04_04bbaba_odBoxOk 5
      ⟨13262, 13275, 2048, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_6 :
    m9t04_04bbaba_odBoxOk 5
      ⟨13275, 13288, 2048, 48, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_7 :
    m9t04_04bbaba_odBoxOk 5
      ⟨26576, 26589, 4096, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_8 :
    m9t04_04bbaba_odBoxOk 5
      ⟨26589, 26602, 4096, 48, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_9 :
    m9t04_04bbaba_odBoxOk 5
      ⟨26602, 26615, 4096, 48, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_10 :
    m9t04_04bbaba_odBoxOk 5
      ⟨26615, 26628, 4096, 48, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_11 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53256, 53269, 8192, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_12 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53269, 53282, 8192, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_13 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53282, 53295, 8192, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_14 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53295, 53308, 8192, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_15 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53308, 53321, 8192, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_16 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53321, 53347, 8192, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_17 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53347, 53373, 8192, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_18 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53373, 53399, 8192, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_19 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53399, 53425, 8192, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_20 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53425, 53451, 8192, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_21 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53451, 53477, 8192, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_22 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53477, 53503, 8192, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_23 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53503, 53555, 8192, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_24 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53555, 53607, 8192, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_25 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53607, 53659, 8192, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_26 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53659, 53711, 8192, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_27 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53711, 53763, 8192, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_28 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53763, 53815, 8192, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_29 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53815, 53867, 8192, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_30 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53867, 53919, 8192, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_31 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53919, 53971, 8192, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_32 :
    m9t04_04bbaba_odBoxOk 5
      ⟨53971, 54023, 8192, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_33 :
    m9t04_04bbaba_odBoxOk 5
      ⟨54023, 54127, 8192, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_34 :
    m9t04_04bbaba_odBoxOk 5
      ⟨54127, 54231, 8192, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_35 :
    m9t04_04bbaba_odBoxOk 5
      ⟨108462, 108631, 16384, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g0_36 :
    m9t04_04bbaba_odBoxOk 5
      ⟨108631, 108800, 16384, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbaba_od5_g0_boxes : List OddFastBox :=
  [⟨6592, 6605, 1024, 42, 14, 1, true⟩, ⟨13210, 13223, 2048, 48, 13, 1, true⟩,
   ⟨13223, 13236, 2048, 48, 14, 1, true⟩, ⟨13236, 13249, 2048, 48, 14, 1, true⟩,
   ⟨13249, 13262, 2048, 48, 14, 1, true⟩, ⟨13262, 13275, 2048, 48, 15, 1, true⟩,
   ⟨13275, 13288, 2048, 48, 17, 1, true⟩, ⟨26576, 26589, 4096, 48, 15, 1, true⟩,
   ⟨26589, 26602, 4096, 48, 16, 1, true⟩, ⟨26602, 26615, 4096, 48, 16, 1, true⟩,
   ⟨26615, 26628, 4096, 48, 16, 1, true⟩, ⟨53256, 53269, 8192, 48, 16, 1, false⟩,
   ⟨53269, 53282, 8192, 48, 16, 1, false⟩, ⟨53282, 53295, 8192, 48, 16, 1, false⟩,
   ⟨53295, 53308, 8192, 48, 16, 1, false⟩, ⟨53308, 53321, 8192, 48, 16, 1, false⟩,
   ⟨53321, 53347, 8192, 48, 17, 1, false⟩, ⟨53347, 53373, 8192, 48, 16, 1, false⟩,
   ⟨53373, 53399, 8192, 48, 16, 1, false⟩, ⟨53399, 53425, 8192, 48, 15, 1, false⟩,
   ⟨53425, 53451, 8192, 48, 14, 1, false⟩, ⟨53451, 53477, 8192, 48, 14, 1, false⟩,
   ⟨53477, 53503, 8192, 48, 14, 1, false⟩, ⟨53503, 53555, 8192, 48, 16, 1, false⟩,
   ⟨53555, 53607, 8192, 48, 15, 1, false⟩, ⟨53607, 53659, 8192, 48, 14, 1, false⟩,
   ⟨53659, 53711, 8192, 48, 14, 1, false⟩, ⟨53711, 53763, 8192, 48, 14, 1, false⟩,
   ⟨53763, 53815, 8192, 48, 14, 1, false⟩, ⟨53815, 53867, 8192, 48, 13, 1, false⟩,
   ⟨53867, 53919, 8192, 48, 13, 1, false⟩, ⟨53919, 53971, 8192, 48, 13, 1, false⟩,
   ⟨53971, 54023, 8192, 48, 13, 1, false⟩, ⟨54023, 54127, 8192, 42, 16, 1, false⟩,
   ⟨54127, 54231, 8192, 42, 14, 1, false⟩, ⟨108462, 108631, 16384, 42, 13, 1, false⟩,
   ⟨108631, 108800, 16384, 42, 13, 1, false⟩]
private theorem m9t04_04bbaba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 5 48 1 108800 16384 6592 1024 m9t04_04bbaba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g0_36 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbaba_od5_g0 :
    OnRect 4135 4136 11120 11121 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbaba_alpha 48 1 5
        6592 1024 108800 16384) :=
  m9t04_04bbaba_gOddSeg 5 6592 1024 (by decide) 108800 16384 (by decide)
    m9t04_04bbaba_od5_g0_boxes rfl m9t04_04bbaba_od5_g0_ok

private theorem m9t04_04bbaba_od5_g1_0 :
    m9t04_04bbaba_odBoxOk 5
      ⟨6959, 6975, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_1 :
    m9t04_04bbaba_odBoxOk 5
      ⟨6975, 6983, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_2 :
    m9t04_04bbaba_odBoxOk 5
      ⟨6983, 6991, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_3 :
    m9t04_04bbaba_odBoxOk 5
      ⟨6991, 6999, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_4 :
    m9t04_04bbaba_odBoxOk 5
      ⟨6999, 7007, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_5 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7007, 7015, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_6 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7015, 7023, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_7 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7023, 7031, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_8 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7031, 7039, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_9 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7039, 7047, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_10 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7047, 7055, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_11 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7055, 7063, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_12 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7063, 7071, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_13 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7071, 7075, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_14 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7075, 7079, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_15 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7079, 7083, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_16 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7083, 7087, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_17 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7087, 7091, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_18 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7091, 7095, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_19 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7095, 7099, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_20 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7099, 7103, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_21 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7103, 7107, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_22 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7107, 7111, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_23 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7111, 7115, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_24 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7115, 7119, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_25 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7119, 7123, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_26 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7123, 7127, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_27 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7127, 7131, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_28 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7131, 7135, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_29 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7135, 7139, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_30 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7139, 7147, 1024, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_31 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7147, 7155, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_32 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7155, 7163, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_33 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7163, 7171, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_34 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7171, 7179, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_35 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7179, 7187, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_36 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7187, 7195, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_37 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7195, 7211, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od5_g1_38 :
    m9t04_04bbaba_odBoxOk 5
      ⟨7211, 7215, 1024, 47, 11, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbaba_od5_g1_boxes : List OddFastBox :=
  [⟨6959, 6975, 1024, 42, 15, 1, false⟩, ⟨6975, 6983, 1024, 42, 12, 1, false⟩,
   ⟨6983, 6991, 1024, 42, 12, 1, false⟩, ⟨6991, 6999, 1024, 42, 12, 1, false⟩,
   ⟨6999, 7007, 1024, 42, 12, 1, false⟩, ⟨7007, 7015, 1024, 42, 13, 1, false⟩,
   ⟨7015, 7023, 1024, 42, 13, 1, false⟩, ⟨7023, 7031, 1024, 42, 13, 1, false⟩,
   ⟨7031, 7039, 1024, 42, 13, 1, false⟩, ⟨7039, 7047, 1024, 42, 14, 1, false⟩,
   ⟨7047, 7055, 1024, 42, 14, 1, false⟩, ⟨7055, 7063, 1024, 42, 14, 1, false⟩,
   ⟨7063, 7071, 1024, 42, 15, 1, false⟩, ⟨7071, 7075, 1024, 48, 14, 1, false⟩,
   ⟨7075, 7079, 1024, 48, 14, 1, false⟩, ⟨7079, 7083, 1024, 48, 14, 1, false⟩,
   ⟨7083, 7087, 1024, 48, 14, 1, false⟩, ⟨7087, 7091, 1024, 48, 14, 1, false⟩,
   ⟨7091, 7095, 1024, 48, 15, 1, false⟩, ⟨7095, 7099, 1024, 48, 15, 1, false⟩,
   ⟨7099, 7103, 1024, 48, 16, 1, false⟩, ⟨7103, 7107, 1024, 48, 16, 1, false⟩,
   ⟨7107, 7111, 1024, 48, 17, 1, false⟩, ⟨7111, 7115, 1024, 48, 17, 1, false⟩,
   ⟨7115, 7119, 1024, 48, 16, 1, false⟩, ⟨7119, 7123, 1024, 48, 16, 1, false⟩,
   ⟨7123, 7127, 1024, 48, 15, 1, false⟩, ⟨7127, 7131, 1024, 48, 14, 1, false⟩,
   ⟨7131, 7135, 1024, 48, 14, 1, false⟩, ⟨7135, 7139, 1024, 48, 14, 1, false⟩,
   ⟨7139, 7147, 1024, 42, 17, 1, false⟩, ⟨7147, 7155, 1024, 42, 14, 1, false⟩,
   ⟨7155, 7163, 1024, 42, 14, 1, false⟩, ⟨7163, 7171, 1024, 42, 13, 1, false⟩,
   ⟨7171, 7179, 1024, 41, 13, 1, false⟩, ⟨7179, 7187, 1024, 41, 12, 1, false⟩,
   ⟨7187, 7195, 1024, 41, 12, 1, false⟩, ⟨7195, 7211, 1024, 41, 14, 1, false⟩,
   ⟨7211, 7215, 1024, 47, 11, 1, false⟩]
private theorem m9t04_04bbaba_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 5 48 1 7215 1024 6959 1024 m9t04_04bbaba_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od5_g1_38 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbaba_od5_g1 :
    OnRect 4135 4136 11120 11121 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbaba_alpha 48 1 5
        6959 1024 7215 1024) :=
  m9t04_04bbaba_gOddSeg 5 6959 1024 (by decide) 7215 1024 (by decide)
    m9t04_04bbaba_od5_g1_boxes rfl m9t04_04bbaba_od5_g1_ok

private theorem m9t04_04bbaba_od6_g0_0 :
    m9t04_04bbaba_odBoxOk 6
      ⟨4023, 4026, 512, 47, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od6_g0_1 :
    m9t04_04bbaba_odBoxOk 6
      ⟨4026, 4029, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od6_g0_2 :
    m9t04_04bbaba_odBoxOk 6
      ⟨4029, 4032, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od6_g0_3 :
    m9t04_04bbaba_odBoxOk 6
      ⟨4032, 4035, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od6_g0_4 :
    m9t04_04bbaba_odBoxOk 6
      ⟨4035, 4038, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od6_g0_5 :
    m9t04_04bbaba_odBoxOk 6
      ⟨4038, 4041, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od6_g0_6 :
    m9t04_04bbaba_odBoxOk 6
      ⟨4041, 4047, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbaba_od6_g0_boxes : List OddFastBox :=
  [⟨4023, 4026, 512, 47, 12, 1, false⟩, ⟨4026, 4029, 512, 47, 13, 1, false⟩,
   ⟨4029, 4032, 512, 47, 13, 1, false⟩, ⟨4032, 4035, 512, 47, 13, 1, false⟩,
   ⟨4035, 4038, 512, 47, 13, 1, false⟩, ⟨4038, 4041, 512, 47, 13, 1, false⟩,
   ⟨4041, 4047, 512, 41, 14, 1, false⟩]
private theorem m9t04_04bbaba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 6 48 1 4047 512 4023 512 m9t04_04bbaba_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od6_g0_6 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbaba_od6_g0 :
    OnRect 4135 4136 11120 11121 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbaba_alpha 48 1 6
        4023 512 4047 512) :=
  m9t04_04bbaba_gOddSeg 6 4023 512 (by decide) 4047 512 (by decide)
    m9t04_04bbaba_od6_g0_boxes rfl m9t04_04bbaba_od6_g0_ok

private theorem m9t04_04bbaba_od7_g0_0 :
    m9t04_04bbaba_odBoxOk 7
      ⟨9049, 9065, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od7_g0_1 :
    m9t04_04bbaba_odBoxOk 7
      ⟨9065, 9081, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbaba_od7_g0_boxes : List OddFastBox :=
  [⟨9049, 9065, 1024, 40, 11, 1, false⟩, ⟨9065, 9081, 1024, 40, 11, 1, false⟩]
private theorem m9t04_04bbaba_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 7 48 1 9081 1024 9049 1024 m9t04_04bbaba_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od7_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbaba_od7_g0 :
    OnRect 4135 4136 11120 11121 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbaba_alpha 48 1 7
        9049 1024 9081 1024) :=
  m9t04_04bbaba_gOddSeg 7 9049 1024 (by decide) 9081 1024 (by decide)
    m9t04_04bbaba_od7_g0_boxes rfl m9t04_04bbaba_od7_g0_ok

private theorem m9t04_04bbaba_od8_g0_0 :
    m9t04_04bbaba_odBoxOk 8
      ⟨10389, 10395, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_g0_1 :
    m9t04_04bbaba_odBoxOk 8
      ⟨10395, 10401, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_g0_2 :
    m9t04_04bbaba_odBoxOk 8
      ⟨10401, 10407, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_g0_3 :
    m9t04_04bbaba_odBoxOk 8
      ⟨10407, 10413, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_g0_4 :
    m9t04_04bbaba_odBoxOk 8
      ⟨10413, 10419, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_g0_5 :
    m9t04_04bbaba_odBoxOk 8
      ⟨10419, 10425, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_g0_6 :
    m9t04_04bbaba_odBoxOk 8
      ⟨10425, 10431, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_g0_7 :
    m9t04_04bbaba_odBoxOk 8
      ⟨10431, 10437, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m9t04_04bbaba_od8_g0_boxes : List OddFastBox :=
  [⟨10389, 10395, 1024, 44, 12, 1, false⟩, ⟨10395, 10401, 1024, 44, 13, 1, false⟩,
   ⟨10401, 10407, 1024, 44, 13, 1, false⟩, ⟨10407, 10413, 1024, 44, 14, 1, false⟩,
   ⟨10413, 10419, 1024, 44, 13, 1, false⟩, ⟨10419, 10425, 1024, 44, 13, 1, false⟩,
   ⟨10425, 10431, 1024, 44, 12, 1, false⟩, ⟨10431, 10437, 1024, 44, 11, 1, false⟩]
private theorem m9t04_04bbaba_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 8 48 1 10437 1024 10389 1024 m9t04_04bbaba_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od8_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od8_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od8_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od8_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04_04bbaba_od8_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04_04bbaba_od8_g0 :
    OnRect 4135 4136 11120 11121 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04_04bbaba_alpha 48 1 8
        10389 1024 10437 1024) :=
  m9t04_04bbaba_gOddSeg 8 10389 1024 (by decide) 10437 1024 (by decide)
    m9t04_04bbaba_od8_g0_boxes rfl m9t04_04bbaba_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
