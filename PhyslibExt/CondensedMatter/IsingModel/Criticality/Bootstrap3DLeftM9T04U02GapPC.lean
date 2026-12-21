/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T04U02Core

/-!
# Tile-level gap boxes for `m9t04u_02` (windows the parent `pcp006` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t04u_02_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t04u_02_m11 m9t04u_02_m12 m9t04u_02_m22
      m9t04u_02_m11Col m9t04u_02_m12Col m9t04u_02_m22Col
      m9t04u_02_hsI m9t04u_02_hσI m9t04u_02_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2066 2068 5568 5569 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t04u_02_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t04u_02_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t04u_02_m11 m9t04u_02_m12 m9t04u_02_m22
    m9t04u_02_m11Col m9t04u_02_m12Col m9t04u_02_m22Col
    (by decide) (by decide) (by decide) m9t04u_02_mat_ok
    m9t04u_02_m11Col_ok m9t04u_02_m12Col_ok m9t04u_02_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t04u_02_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t04u_02_pPos m9t04u_02_pNeg
      m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2066 2068 5568 5569 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04u_02_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t04u_02_δ0I.Mem s35_scale
      (((5568 + 5569 - (2066 + 2068) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t04u_02_hδI.Mem s35_scale
      (((5569 - 5568 + (2068 - 2066) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t04u_02_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t04u_02_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t04u_02_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t04u_02_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t04u_02_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t04u_02_psi_ok
    m9t04u_02_pPosCol_ok m9t04u_02_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t04u_02_ev2_g0_0 :
    m9t04u_02_evBoxOk 2
      ⟨768, 769, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev2_g0_1 :
    m9t04u_02_evBoxOk 2
      ⟨769, 771, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev2_g0_2 :
    m9t04u_02_evBoxOk 2
      ⟨771, 772, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private def m9t04u_02_ev2_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 7, 1⟩, ⟨769, 771, 256, 23, 7, 1⟩, ⟨771, 772, 256, 27, 6, 1⟩]
private theorem m9t04u_02_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9t04u_02_m11 m9t04u_02_m12 m9t04u_02_m22
      m9t04u_02_m11Col m9t04u_02_m12Col m9t04u_02_m22Col
      m9t04u_02_hsI m9t04u_02_hσI m9t04u_02_heI
      2 48 1 772 256 768 256 m9t04u_02_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9t04u_02_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t04u_02_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t04u_02_ev2_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m9t04u_02_ev2_g0 :
    OnRect 2066 2068 5568 5569 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t04u_02_alpha 48 1 2
        768 256 772 256) :=
  m9t04u_02_gEvenSeg 2 768 256 (by decide) 772 256 (by decide)
    m9t04u_02_ev2_g0_boxes rfl m9t04u_02_ev2_g0_ok

private theorem m9t04u_02_ev4_g0_0 :
    m9t04u_02_evBoxOk 4
      ⟨2560, 2561, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev4_g0_1 :
    m9t04u_02_evBoxOk 4
      ⟨2561, 2563, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev4_g0_2 :
    m9t04u_02_evBoxOk 4
      ⟨2563, 2567, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04u_02_ev4_g0_3 :
    m9t04u_02_evBoxOk 4
      ⟨2567, 2568, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private def m9t04u_02_ev4_g0_boxes : List EvenFastBox :=
  [⟨2560, 2561, 512, 26, 7, 1⟩, ⟨2561, 2563, 512, 26, 6, 1⟩, ⟨2563, 2567, 512, 22, 6, 1⟩,
   ⟨2567, 2568, 512, 26, 5, 1⟩]
private theorem m9t04u_02_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9t04u_02_m11 m9t04u_02_m12 m9t04u_02_m22
      m9t04u_02_m11Col m9t04u_02_m12Col m9t04u_02_m22Col
      m9t04u_02_hsI m9t04u_02_hσI m9t04u_02_heI
      4 48 1 2568 512 2560 512 m9t04u_02_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9t04u_02_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t04u_02_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t04u_02_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t04u_02_ev4_g0_3 <|
  checkEvenSegFast_nil (by decide)

private theorem m9t04u_02_ev4_g0 :
    OnRect 2066 2068 5568 5569 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t04u_02_alpha 48 1 4
        2560 512 2568 512) :=
  m9t04u_02_gEvenSeg 4 2560 512 (by decide) 2568 512 (by decide)
    m9t04u_02_ev4_g0_boxes rfl m9t04u_02_ev4_g0_ok

private theorem m9t04u_02_od0_g0_0 :
    m9t04u_02_odBoxOk 0
      ⟨6815, 6825, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od0_g0_1 :
    m9t04u_02_odBoxOk 0
      ⟨6825, 6835, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od0_g0_2 :
    m9t04u_02_odBoxOk 0
      ⟨6835, 6845, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od0_g0_3 :
    m9t04u_02_odBoxOk 0
      ⟨6845, 6855, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od0_g0_4 :
    m9t04u_02_odBoxOk 0
      ⟨6855, 6865, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od0_g0_5 :
    m9t04u_02_odBoxOk 0
      ⟨6865, 6875, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od0_g0_6 :
    m9t04u_02_odBoxOk 0
      ⟨6875, 6885, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od0_g0_7 :
    m9t04u_02_odBoxOk 0
      ⟨6885, 6895, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04u_02_od0_g0_boxes : List OddFastBox :=
  [⟨6815, 6825, 1024, 42, 12, 1, false⟩, ⟨6825, 6835, 1024, 42, 12, 1, false⟩,
   ⟨6835, 6845, 1024, 42, 13, 1, false⟩, ⟨6845, 6855, 1024, 42, 13, 1, false⟩,
   ⟨6855, 6865, 1024, 42, 13, 1, false⟩, ⟨6865, 6875, 1024, 42, 13, 1, false⟩,
   ⟨6875, 6885, 1024, 42, 12, 1, false⟩, ⟨6885, 6895, 1024, 42, 12, 1, false⟩]
private theorem m9t04u_02_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 0 48 1 6895 1024 6815 1024 m9t04u_02_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od0_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od0_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od0_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od0_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od0_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04u_02_od0_g0 :
    OnRect 2066 2068 5568 5569 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04u_02_alpha 48 1 0
        6815 1024 6895 1024) :=
  m9t04u_02_gOddSeg 0 6815 1024 (by decide) 6895 1024 (by decide)
    m9t04u_02_od0_g0_boxes rfl m9t04u_02_od0_g0_ok

private theorem m9t04u_02_od2_g0_0 :
    m9t04u_02_odBoxOk 2
      ⟨4024, 4037, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_1 :
    m9t04u_02_odBoxOk 2
      ⟨4037, 4050, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_2 :
    m9t04u_02_odBoxOk 2
      ⟨4050, 4063, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_3 :
    m9t04u_02_odBoxOk 2
      ⟨4063, 4076, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_4 :
    m9t04u_02_odBoxOk 2
      ⟨4076, 4089, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_5 :
    m9t04u_02_odBoxOk 2
      ⟨4089, 4102, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_6 :
    m9t04u_02_odBoxOk 2
      ⟨4102, 4115, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_7 :
    m9t04u_02_odBoxOk 2
      ⟨4115, 4128, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_8 :
    m9t04u_02_odBoxOk 2
      ⟨4128, 4141, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_9 :
    m9t04u_02_odBoxOk 2
      ⟨4141, 4154, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_10 :
    m9t04u_02_odBoxOk 2
      ⟨4154, 4167, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_11 :
    m9t04u_02_odBoxOk 2
      ⟨4167, 4180, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_12 :
    m9t04u_02_odBoxOk 2
      ⟨4180, 4193, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_13 :
    m9t04u_02_odBoxOk 2
      ⟨4193, 4206, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_14 :
    m9t04u_02_odBoxOk 2
      ⟨4206, 4219, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_15 :
    m9t04u_02_odBoxOk 2
      ⟨4219, 4232, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_16 :
    m9t04u_02_odBoxOk 2
      ⟨4232, 4245, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_17 :
    m9t04u_02_odBoxOk 2
      ⟨4245, 4258, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_18 :
    m9t04u_02_odBoxOk 2
      ⟨4258, 4271, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_19 :
    m9t04u_02_odBoxOk 2
      ⟨4271, 4284, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_20 :
    m9t04u_02_odBoxOk 2
      ⟨4284, 4297, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_21 :
    m9t04u_02_odBoxOk 2
      ⟨4297, 4310, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_22 :
    m9t04u_02_odBoxOk 2
      ⟨4310, 4323, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_23 :
    m9t04u_02_odBoxOk 2
      ⟨4323, 4336, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_24 :
    m9t04u_02_odBoxOk 2
      ⟨4336, 4349, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_25 :
    m9t04u_02_odBoxOk 2
      ⟨4349, 4362, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_26 :
    m9t04u_02_odBoxOk 2
      ⟨4362, 4375, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_27 :
    m9t04u_02_odBoxOk 2
      ⟨4375, 4388, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_28 :
    m9t04u_02_odBoxOk 2
      ⟨2194, 2207, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g0_29 :
    m9t04u_02_odBoxOk 2
      ⟨2207, 2220, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t04u_02_od2_g0_boxes : List OddFastBox :=
  [⟨4024, 4037, 1024, 45, 13, 1, false⟩, ⟨4037, 4050, 1024, 45, 13, 1, false⟩,
   ⟨4050, 4063, 1024, 45, 13, 1, false⟩, ⟨4063, 4076, 1024, 45, 13, 1, false⟩,
   ⟨4076, 4089, 1024, 45, 13, 1, false⟩, ⟨4089, 4102, 1024, 45, 13, 1, false⟩,
   ⟨4102, 4115, 1024, 44, 13, 1, false⟩, ⟨4115, 4128, 1024, 44, 13, 1, false⟩,
   ⟨4128, 4141, 1024, 44, 13, 1, false⟩, ⟨4141, 4154, 1024, 44, 13, 1, false⟩,
   ⟨4154, 4167, 1024, 44, 14, 1, false⟩, ⟨4167, 4180, 1024, 44, 14, 1, false⟩,
   ⟨4180, 4193, 1024, 44, 13, 1, false⟩, ⟨4193, 4206, 1024, 44, 13, 1, false⟩,
   ⟨4206, 4219, 1024, 44, 13, 1, false⟩, ⟨4219, 4232, 1024, 44, 13, 1, false⟩,
   ⟨4232, 4245, 1024, 44, 13, 1, false⟩, ⟨4245, 4258, 1024, 44, 13, 1, false⟩,
   ⟨4258, 4271, 1024, 44, 13, 1, false⟩, ⟨4271, 4284, 1024, 44, 13, 1, false⟩,
   ⟨4284, 4297, 1024, 44, 13, 1, false⟩, ⟨4297, 4310, 1024, 44, 13, 1, false⟩,
   ⟨4310, 4323, 1024, 44, 13, 1, false⟩, ⟨4323, 4336, 1024, 44, 13, 1, false⟩,
   ⟨4336, 4349, 1024, 44, 13, 1, false⟩, ⟨4349, 4362, 1024, 44, 13, 1, false⟩,
   ⟨4362, 4375, 1024, 44, 13, 1, false⟩, ⟨4375, 4388, 1024, 44, 13, 1, false⟩,
   ⟨2194, 2207, 512, 44, 15, 1, false⟩, ⟨2207, 2220, 512, 44, 14, 1, false⟩]
private theorem m9t04u_02_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 2 48 1 2220 512 4024 1024 m9t04u_02_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g0_29 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04u_02_od2_g0 :
    OnRect 2066 2068 5568 5569 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04u_02_alpha 48 1 2
        4024 1024 2220 512) :=
  m9t04u_02_gOddSeg 2 4024 1024 (by decide) 2220 512 (by decide)
    m9t04u_02_od2_g0_boxes rfl m9t04u_02_od2_g0_ok

private theorem m9t04u_02_od2_g1_0 :
    m9t04u_02_odBoxOk 2
      ⟨5314, 5329, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_1 :
    m9t04u_02_odBoxOk 2
      ⟨5329, 5344, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_2 :
    m9t04u_02_odBoxOk 2
      ⟨5344, 5359, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_3 :
    m9t04u_02_odBoxOk 2
      ⟨5359, 5374, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_4 :
    m9t04u_02_odBoxOk 2
      ⟨5374, 5389, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_5 :
    m9t04u_02_odBoxOk 2
      ⟨5389, 5404, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_6 :
    m9t04u_02_odBoxOk 2
      ⟨5404, 5419, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_7 :
    m9t04u_02_odBoxOk 2
      ⟨5419, 5434, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_8 :
    m9t04u_02_odBoxOk 2
      ⟨5434, 5449, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_9 :
    m9t04u_02_odBoxOk 2
      ⟨5449, 5464, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_10 :
    m9t04u_02_odBoxOk 2
      ⟨5464, 5479, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_11 :
    m9t04u_02_odBoxOk 2
      ⟨5479, 5494, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_12 :
    m9t04u_02_odBoxOk 2
      ⟨5494, 5509, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_13 :
    m9t04u_02_odBoxOk 2
      ⟨5509, 5524, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_14 :
    m9t04u_02_odBoxOk 2
      ⟨5524, 5539, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_15 :
    m9t04u_02_odBoxOk 2
      ⟨5539, 5554, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_16 :
    m9t04u_02_odBoxOk 2
      ⟨5554, 5569, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_17 :
    m9t04u_02_odBoxOk 2
      ⟨5569, 5584, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_18 :
    m9t04u_02_odBoxOk 2
      ⟨5584, 5599, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_19 :
    m9t04u_02_odBoxOk 2
      ⟨5599, 5614, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_20 :
    m9t04u_02_odBoxOk 2
      ⟨5614, 5629, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_21 :
    m9t04u_02_odBoxOk 2
      ⟨5629, 5644, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_22 :
    m9t04u_02_odBoxOk 2
      ⟨5644, 5659, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_23 :
    m9t04u_02_odBoxOk 2
      ⟨5659, 5674, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_24 :
    m9t04u_02_odBoxOk 2
      ⟨5674, 5689, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_25 :
    m9t04u_02_odBoxOk 2
      ⟨5689, 5704, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_26 :
    m9t04u_02_odBoxOk 2
      ⟨5704, 5719, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_27 :
    m9t04u_02_odBoxOk 2
      ⟨5719, 5734, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_28 :
    m9t04u_02_odBoxOk 2
      ⟨5734, 5749, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_29 :
    m9t04u_02_odBoxOk 2
      ⟨5749, 5764, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_30 :
    m9t04u_02_odBoxOk 2
      ⟨5764, 5779, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od2_g1_31 :
    m9t04u_02_odBoxOk 2
      ⟨5779, 5794, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04u_02_od2_g1_boxes : List OddFastBox :=
  [⟨5314, 5329, 1024, 43, 12, 1, false⟩, ⟨5329, 5344, 1024, 43, 12, 1, false⟩,
   ⟨5344, 5359, 1024, 43, 12, 1, false⟩, ⟨5359, 5374, 1024, 43, 12, 1, false⟩,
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
   ⟨5764, 5779, 1024, 43, 12, 1, false⟩, ⟨5779, 5794, 1024, 43, 12, 1, false⟩]
private theorem m9t04u_02_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 2 48 1 5794 1024 5314 1024 m9t04u_02_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od2_g1_31 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04u_02_od2_g1 :
    OnRect 2066 2068 5568 5569 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04u_02_alpha 48 1 2
        5314 1024 5794 1024) :=
  m9t04u_02_gOddSeg 2 5314 1024 (by decide) 5794 1024 (by decide)
    m9t04u_02_od2_g1_boxes rfl m9t04u_02_od2_g1_ok

private theorem m9t04u_02_od3_g0_0 :
    m9t04u_02_odBoxOk 3
      ⟨9222, 9239, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_1 :
    m9t04u_02_odBoxOk 3
      ⟨9239, 9256, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_2 :
    m9t04u_02_odBoxOk 3
      ⟨9256, 9273, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_3 :
    m9t04u_02_odBoxOk 3
      ⟨9273, 9290, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_4 :
    m9t04u_02_odBoxOk 3
      ⟨9290, 9307, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_5 :
    m9t04u_02_odBoxOk 3
      ⟨9307, 9324, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_6 :
    m9t04u_02_odBoxOk 3
      ⟨9324, 9341, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_7 :
    m9t04u_02_odBoxOk 3
      ⟨9341, 9358, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_8 :
    m9t04u_02_odBoxOk 3
      ⟨9358, 9375, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_9 :
    m9t04u_02_odBoxOk 3
      ⟨9375, 9392, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_10 :
    m9t04u_02_odBoxOk 3
      ⟨9392, 9409, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_11 :
    m9t04u_02_odBoxOk 3
      ⟨9409, 9426, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_12 :
    m9t04u_02_odBoxOk 3
      ⟨18852, 18869, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_13 :
    m9t04u_02_odBoxOk 3
      ⟨18869, 18886, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_14 :
    m9t04u_02_odBoxOk 3
      ⟨18886, 18903, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_15 :
    m9t04u_02_odBoxOk 3
      ⟨18903, 18920, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_16 :
    m9t04u_02_odBoxOk 3
      ⟨18920, 18937, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_17 :
    m9t04u_02_odBoxOk 3
      ⟨18937, 18954, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_18 :
    m9t04u_02_odBoxOk 3
      ⟨18954, 18971, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_19 :
    m9t04u_02_odBoxOk 3
      ⟨18971, 18988, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_20 :
    m9t04u_02_odBoxOk 3
      ⟨18988, 19005, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_21 :
    m9t04u_02_odBoxOk 3
      ⟨19005, 19022, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_22 :
    m9t04u_02_odBoxOk 3
      ⟨19022, 19039, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_23 :
    m9t04u_02_odBoxOk 3
      ⟨19039, 19056, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_24 :
    m9t04u_02_odBoxOk 3
      ⟨9528, 9545, 2048, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_25 :
    m9t04u_02_odBoxOk 3
      ⟨9545, 9562, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_26 :
    m9t04u_02_odBoxOk 3
      ⟨9562, 9579, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_27 :
    m9t04u_02_odBoxOk 3
      ⟨9579, 9596, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_28 :
    m9t04u_02_odBoxOk 3
      ⟨9596, 9613, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_29 :
    m9t04u_02_odBoxOk 3
      ⟨9613, 9630, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_30 :
    m9t04u_02_odBoxOk 3
      ⟨9630, 9647, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_31 :
    m9t04u_02_odBoxOk 3
      ⟨9647, 9664, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_32 :
    m9t04u_02_odBoxOk 3
      ⟨9664, 9681, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_33 :
    m9t04u_02_odBoxOk 3
      ⟨9681, 9698, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_34 :
    m9t04u_02_odBoxOk 3
      ⟨9698, 9715, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_35 :
    m9t04u_02_odBoxOk 3
      ⟨9715, 9749, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g0_36 :
    m9t04u_02_odBoxOk 3
      ⟨9749, 9766, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04u_02_od3_g0_boxes : List OddFastBox :=
  [⟨9222, 9239, 2048, 44, 13, 1, false⟩, ⟨9239, 9256, 2048, 44, 13, 1, false⟩,
   ⟨9256, 9273, 2048, 44, 13, 1, false⟩, ⟨9273, 9290, 2048, 44, 14, 1, false⟩,
   ⟨9290, 9307, 2048, 44, 14, 1, false⟩, ⟨9307, 9324, 2048, 44, 14, 1, false⟩,
   ⟨9324, 9341, 2048, 44, 14, 1, false⟩, ⟨9341, 9358, 2048, 44, 14, 1, false⟩,
   ⟨9358, 9375, 2048, 44, 14, 1, false⟩, ⟨9375, 9392, 2048, 44, 15, 1, false⟩,
   ⟨9392, 9409, 2048, 44, 16, 1, false⟩, ⟨9409, 9426, 2048, 44, 16, 1, false⟩,
   ⟨18852, 18869, 4096, 50, 14, 1, false⟩, ⟨18869, 18886, 4096, 50, 14, 1, false⟩,
   ⟨18886, 18903, 4096, 50, 14, 1, false⟩, ⟨18903, 18920, 4096, 50, 14, 1, false⟩,
   ⟨18920, 18937, 4096, 50, 14, 1, false⟩, ⟨18937, 18954, 4096, 50, 14, 1, false⟩,
   ⟨18954, 18971, 4096, 50, 14, 1, false⟩, ⟨18971, 18988, 4096, 50, 14, 1, false⟩,
   ⟨18988, 19005, 4096, 50, 14, 1, false⟩, ⟨19005, 19022, 4096, 50, 14, 1, false⟩,
   ⟨19022, 19039, 4096, 50, 14, 1, false⟩, ⟨19039, 19056, 4096, 50, 14, 1, false⟩,
   ⟨9528, 9545, 2048, 44, 17, 1, false⟩, ⟨9545, 9562, 2048, 44, 16, 1, false⟩,
   ⟨9562, 9579, 2048, 44, 15, 1, false⟩, ⟨9579, 9596, 2048, 44, 14, 1, false⟩,
   ⟨9596, 9613, 2048, 44, 14, 1, false⟩, ⟨9613, 9630, 2048, 44, 14, 1, false⟩,
   ⟨9630, 9647, 2048, 44, 14, 1, false⟩, ⟨9647, 9664, 2048, 44, 14, 1, false⟩,
   ⟨9664, 9681, 2048, 44, 14, 1, false⟩, ⟨9681, 9698, 2048, 44, 13, 1, false⟩,
   ⟨9698, 9715, 2048, 44, 13, 1, false⟩, ⟨9715, 9749, 2048, 44, 16, 1, false⟩,
   ⟨9749, 9766, 2048, 44, 12, 1, false⟩]
private theorem m9t04u_02_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 3 48 1 9766 2048 9222 2048 m9t04u_02_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g0_36 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04u_02_od3_g0 :
    OnRect 2066 2068 5568 5569 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04u_02_alpha 48 1 3
        9222 2048 9766 2048) :=
  m9t04u_02_gOddSeg 3 9222 2048 (by decide) 9766 2048 (by decide)
    m9t04u_02_od3_g0_boxes rfl m9t04u_02_od3_g0_ok

private theorem m9t04u_02_od3_g1_0 :
    m9t04u_02_odBoxOk 3
      ⟨6089, 6109, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g1_1 :
    m9t04u_02_odBoxOk 3
      ⟨6109, 6119, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g1_2 :
    m9t04u_02_odBoxOk 3
      ⟨6119, 6129, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g1_3 :
    m9t04u_02_odBoxOk 3
      ⟨6129, 6139, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g1_4 :
    m9t04u_02_odBoxOk 3
      ⟨6139, 6149, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g1_5 :
    m9t04u_02_odBoxOk 3
      ⟨6149, 6159, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g1_6 :
    m9t04u_02_odBoxOk 3
      ⟨6159, 6169, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g1_7 :
    m9t04u_02_odBoxOk 3
      ⟨6169, 6179, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g1_8 :
    m9t04u_02_odBoxOk 3
      ⟨6179, 6189, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g1_9 :
    m9t04u_02_odBoxOk 3
      ⟨6189, 6199, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g1_10 :
    m9t04u_02_odBoxOk 3
      ⟨6199, 6209, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g1_11 :
    m9t04u_02_odBoxOk 3
      ⟨6209, 6219, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g1_12 :
    m9t04u_02_odBoxOk 3
      ⟨6219, 6239, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od3_g1_13 :
    m9t04u_02_odBoxOk 3
      ⟨6239, 6249, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04u_02_od3_g1_boxes : List OddFastBox :=
  [⟨6089, 6109, 1024, 43, 14, 1, false⟩, ⟨6109, 6119, 1024, 43, 12, 1, false⟩,
   ⟨6119, 6129, 1024, 43, 12, 1, false⟩, ⟨6129, 6139, 1024, 43, 12, 1, false⟩,
   ⟨6139, 6149, 1024, 43, 12, 1, false⟩, ⟨6149, 6159, 1024, 42, 12, 1, false⟩,
   ⟨6159, 6169, 1024, 42, 12, 1, false⟩, ⟨6169, 6179, 1024, 42, 12, 1, false⟩,
   ⟨6179, 6189, 1024, 42, 12, 1, false⟩, ⟨6189, 6199, 1024, 42, 12, 1, false⟩,
   ⟨6199, 6209, 1024, 42, 12, 1, false⟩, ⟨6209, 6219, 1024, 42, 12, 1, false⟩,
   ⟨6219, 6239, 1024, 42, 14, 1, false⟩, ⟨6239, 6249, 1024, 42, 12, 1, false⟩]
private theorem m9t04u_02_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 3 48 1 6249 1024 6089 1024 m9t04u_02_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od3_g1_13 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04u_02_od3_g1 :
    OnRect 2066 2068 5568 5569 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04u_02_alpha 48 1 3
        6089 1024 6249 1024) :=
  m9t04u_02_gOddSeg 3 6089 1024 (by decide) 6249 1024 (by decide)
    m9t04u_02_od3_g1_boxes rfl m9t04u_02_od3_g1_ok

private theorem m9t04u_02_od4_g0_0 :
    m9t04u_02_odBoxOk 4
      ⟨320, 321, 64, 43, 16, 1, true⟩ = true := by
  decide +kernel
private def m9t04u_02_od4_g0_boxes : List OddFastBox :=
  [⟨320, 321, 64, 43, 16, 1, true⟩]
private theorem m9t04u_02_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 4 48 1 321 64 320 64 m9t04u_02_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od4_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04u_02_od4_g0 :
    OnRect 2066 2068 5568 5569 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04u_02_alpha 48 1 4
        320 64 321 64) :=
  m9t04u_02_gOddSeg 4 320 64 (by decide) 321 64 (by decide)
    m9t04u_02_od4_g0_boxes rfl m9t04u_02_od4_g0_ok

private theorem m9t04u_02_od4_g1_0 :
    m9t04u_02_odBoxOk 4
      ⟨6235, 6245, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_g1_1 :
    m9t04u_02_odBoxOk 4
      ⟨6245, 6255, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_g1_2 :
    m9t04u_02_odBoxOk 4
      ⟨6255, 6260, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_g1_3 :
    m9t04u_02_odBoxOk 4
      ⟨6260, 6265, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_g1_4 :
    m9t04u_02_odBoxOk 4
      ⟨6265, 6270, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_g1_5 :
    m9t04u_02_odBoxOk 4
      ⟨6270, 6275, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_g1_6 :
    m9t04u_02_odBoxOk 4
      ⟨6275, 6280, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_g1_7 :
    m9t04u_02_odBoxOk 4
      ⟨6280, 6285, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_g1_8 :
    m9t04u_02_odBoxOk 4
      ⟨6285, 6295, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_g1_9 :
    m9t04u_02_odBoxOk 4
      ⟨6295, 6305, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_g1_10 :
    m9t04u_02_odBoxOk 4
      ⟨6305, 6315, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t04u_02_od4_g1_boxes : List OddFastBox :=
  [⟨6235, 6245, 1024, 42, 13, 1, false⟩, ⟨6245, 6255, 1024, 42, 14, 1, false⟩,
   ⟨6255, 6260, 1024, 48, 13, 1, false⟩, ⟨6260, 6265, 1024, 48, 14, 1, false⟩,
   ⟨6265, 6270, 1024, 48, 14, 1, false⟩, ⟨6270, 6275, 1024, 48, 15, 1, false⟩,
   ⟨6275, 6280, 1024, 48, 15, 1, false⟩, ⟨6280, 6285, 1024, 48, 14, 1, false⟩,
   ⟨6285, 6295, 1024, 42, 15, 1, false⟩, ⟨6295, 6305, 1024, 42, 13, 1, false⟩,
   ⟨6305, 6315, 1024, 42, 13, 1, false⟩]
private theorem m9t04u_02_od4_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 4 48 1 6315 1024 6235 1024 m9t04u_02_od4_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od4_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od4_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od4_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od4_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od4_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od4_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od4_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od4_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od4_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od4_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od4_g1_10 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04u_02_od4_g1 :
    OnRect 2066 2068 5568 5569 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04u_02_alpha 48 1 4
        6235 1024 6315 1024) :=
  m9t04u_02_gOddSeg 4 6235 1024 (by decide) 6315 1024 (by decide)
    m9t04u_02_od4_g1_boxes rfl m9t04u_02_od4_g1_ok

private theorem m9t04u_02_od5_g0_0 :
    m9t04u_02_odBoxOk 5
      ⟨6592, 6605, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g0_1 :
    m9t04u_02_odBoxOk 5
      ⟨6605, 6618, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g0_2 :
    m9t04u_02_odBoxOk 5
      ⟨6618, 6631, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g0_3 :
    m9t04u_02_odBoxOk 5
      ⟨6631, 6644, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g0_4 :
    m9t04u_02_odBoxOk 5
      ⟨6644, 6657, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g0_5 :
    m9t04u_02_odBoxOk 5
      ⟨6657, 6670, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g0_6 :
    m9t04u_02_odBoxOk 5
      ⟨6670, 6683, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g0_7 :
    m9t04u_02_odBoxOk 5
      ⟨6683, 6696, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g0_8 :
    m9t04u_02_odBoxOk 5
      ⟨6696, 6709, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g0_9 :
    m9t04u_02_odBoxOk 5
      ⟨6709, 6722, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g0_10 :
    m9t04u_02_odBoxOk 5
      ⟨6722, 6735, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g0_11 :
    m9t04u_02_odBoxOk 5
      ⟨6735, 6748, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g0_12 :
    m9t04u_02_odBoxOk 5
      ⟨6748, 6761, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g0_13 :
    m9t04u_02_odBoxOk 5
      ⟨6761, 6774, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g0_14 :
    m9t04u_02_odBoxOk 5
      ⟨6774, 6787, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g0_15 :
    m9t04u_02_odBoxOk 5
      ⟨6787, 6800, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04u_02_od5_g0_boxes : List OddFastBox :=
  [⟨6592, 6605, 1024, 42, 13, 1, true⟩, ⟨6605, 6618, 1024, 42, 13, 1, true⟩,
   ⟨6618, 6631, 1024, 42, 13, 1, true⟩, ⟨6631, 6644, 1024, 42, 13, 1, true⟩,
   ⟨6644, 6657, 1024, 42, 13, 1, true⟩, ⟨6657, 6670, 1024, 42, 16, 1, false⟩,
   ⟨6670, 6683, 1024, 42, 15, 1, false⟩, ⟨6683, 6696, 1024, 42, 14, 1, false⟩,
   ⟨6696, 6709, 1024, 42, 14, 1, false⟩, ⟨6709, 6722, 1024, 42, 14, 1, false⟩,
   ⟨6722, 6735, 1024, 42, 14, 1, false⟩, ⟨6735, 6748, 1024, 42, 13, 1, false⟩,
   ⟨6748, 6761, 1024, 42, 13, 1, false⟩, ⟨6761, 6774, 1024, 42, 13, 1, false⟩,
   ⟨6774, 6787, 1024, 42, 13, 1, false⟩, ⟨6787, 6800, 1024, 42, 12, 1, false⟩]
private theorem m9t04u_02_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 5 48 1 6800 1024 6592 1024 m9t04u_02_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04u_02_od5_g0 :
    OnRect 2066 2068 5568 5569 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04u_02_alpha 48 1 5
        6592 1024 6800 1024) :=
  m9t04u_02_gOddSeg 5 6592 1024 (by decide) 6800 1024 (by decide)
    m9t04u_02_od5_g0_boxes rfl m9t04u_02_od5_g0_ok

private theorem m9t04u_02_od5_g1_0 :
    m9t04u_02_odBoxOk 5
      ⟨6959, 6975, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_1 :
    m9t04u_02_odBoxOk 5
      ⟨6975, 6991, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_2 :
    m9t04u_02_odBoxOk 5
      ⟨6991, 7007, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_3 :
    m9t04u_02_odBoxOk 5
      ⟨7007, 7023, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_4 :
    m9t04u_02_odBoxOk 5
      ⟨7023, 7039, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_5 :
    m9t04u_02_odBoxOk 5
      ⟨7039, 7055, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_6 :
    m9t04u_02_odBoxOk 5
      ⟨7055, 7063, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_7 :
    m9t04u_02_odBoxOk 5
      ⟨7063, 7071, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_8 :
    m9t04u_02_odBoxOk 5
      ⟨7071, 7079, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_9 :
    m9t04u_02_odBoxOk 5
      ⟨7079, 7087, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_10 :
    m9t04u_02_odBoxOk 5
      ⟨7087, 7095, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_11 :
    m9t04u_02_odBoxOk 5
      ⟨7095, 7103, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_12 :
    m9t04u_02_odBoxOk 5
      ⟨7103, 7111, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_13 :
    m9t04u_02_odBoxOk 5
      ⟨7111, 7119, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_14 :
    m9t04u_02_odBoxOk 5
      ⟨7119, 7127, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_15 :
    m9t04u_02_odBoxOk 5
      ⟨7127, 7135, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_16 :
    m9t04u_02_odBoxOk 5
      ⟨7135, 7143, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_17 :
    m9t04u_02_odBoxOk 5
      ⟨7143, 7151, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_18 :
    m9t04u_02_odBoxOk 5
      ⟨7151, 7159, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_19 :
    m9t04u_02_odBoxOk 5
      ⟨7159, 7167, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_20 :
    m9t04u_02_odBoxOk 5
      ⟨7167, 7175, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_21 :
    m9t04u_02_odBoxOk 5
      ⟨7175, 7191, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_22 :
    m9t04u_02_odBoxOk 5
      ⟨7191, 7203, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od5_g1_23 :
    m9t04u_02_odBoxOk 5
      ⟨7203, 7215, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04u_02_od5_g1_boxes : List OddFastBox :=
  [⟨6959, 6975, 1024, 42, 13, 1, false⟩, ⟨6975, 6991, 1024, 42, 13, 1, false⟩,
   ⟨6991, 7007, 1024, 42, 13, 1, false⟩, ⟨7007, 7023, 1024, 42, 14, 1, false⟩,
   ⟨7023, 7039, 1024, 42, 14, 1, false⟩, ⟨7039, 7055, 1024, 42, 15, 1, false⟩,
   ⟨7055, 7063, 1024, 42, 12, 1, false⟩, ⟨7063, 7071, 1024, 42, 12, 1, false⟩,
   ⟨7071, 7079, 1024, 42, 12, 1, false⟩, ⟨7079, 7087, 1024, 42, 12, 1, false⟩,
   ⟨7087, 7095, 1024, 42, 13, 1, false⟩, ⟨7095, 7103, 1024, 42, 13, 1, false⟩,
   ⟨7103, 7111, 1024, 42, 13, 1, false⟩, ⟨7111, 7119, 1024, 42, 13, 1, false⟩,
   ⟨7119, 7127, 1024, 42, 13, 1, false⟩, ⟨7127, 7135, 1024, 42, 13, 1, false⟩,
   ⟨7135, 7143, 1024, 42, 13, 1, false⟩, ⟨7143, 7151, 1024, 42, 13, 1, false⟩,
   ⟨7151, 7159, 1024, 42, 12, 1, false⟩, ⟨7159, 7167, 1024, 42, 12, 1, false⟩,
   ⟨7167, 7175, 1024, 42, 12, 1, false⟩, ⟨7175, 7191, 1024, 41, 14, 1, false⟩,
   ⟨7191, 7203, 1024, 41, 12, 1, false⟩, ⟨7203, 7215, 1024, 41, 12, 1, false⟩]
private theorem m9t04u_02_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 5 48 1 7215 1024 6959 1024 m9t04u_02_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od5_g1_23 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04u_02_od5_g1 :
    OnRect 2066 2068 5568 5569 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04u_02_alpha 48 1 5
        6959 1024 7215 1024) :=
  m9t04u_02_gOddSeg 5 6959 1024 (by decide) 7215 1024 (by decide)
    m9t04u_02_od5_g1_boxes rfl m9t04u_02_od5_g1_ok

private theorem m9t04u_02_od6_g0_0 :
    m9t04u_02_odBoxOk 6
      ⟨4023, 4029, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od6_g0_1 :
    m9t04u_02_odBoxOk 6
      ⟨4029, 4035, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od6_g0_2 :
    m9t04u_02_odBoxOk 6
      ⟨4035, 4041, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od6_g0_3 :
    m9t04u_02_odBoxOk 6
      ⟨4041, 4047, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t04u_02_od6_g0_boxes : List OddFastBox :=
  [⟨4023, 4029, 512, 41, 13, 1, false⟩, ⟨4029, 4035, 512, 41, 14, 1, false⟩,
   ⟨4035, 4041, 512, 41, 13, 1, false⟩, ⟨4041, 4047, 512, 41, 13, 1, false⟩]
private theorem m9t04u_02_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 6 48 1 4047 512 4023 512 m9t04u_02_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04u_02_od6_g0 :
    OnRect 2066 2068 5568 5569 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04u_02_alpha 48 1 6
        4023 512 4047 512) :=
  m9t04u_02_gOddSeg 6 4023 512 (by decide) 4047 512 (by decide)
    m9t04u_02_od6_g0_boxes rfl m9t04u_02_od6_g0_ok

private theorem m9t04u_02_od7_g0_0 :
    m9t04u_02_odBoxOk 7
      ⟨9049, 9057, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_g0_1 :
    m9t04u_02_odBoxOk 7
      ⟨9057, 9065, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_g0_2 :
    m9t04u_02_odBoxOk 7
      ⟨9065, 9073, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od7_g0_3 :
    m9t04u_02_odBoxOk 7
      ⟨9073, 9081, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t04u_02_od7_g0_boxes : List OddFastBox :=
  [⟨9049, 9057, 1024, 40, 12, 1, false⟩, ⟨9057, 9065, 1024, 40, 12, 1, false⟩,
   ⟨9065, 9073, 1024, 40, 12, 1, false⟩, ⟨9073, 9081, 1024, 40, 12, 1, false⟩]
private theorem m9t04u_02_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 7 48 1 9081 1024 9049 1024 m9t04u_02_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od7_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04u_02_od7_g0 :
    OnRect 2066 2068 5568 5569 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04u_02_alpha 48 1 7
        9049 1024 9081 1024) :=
  m9t04u_02_gOddSeg 7 9049 1024 (by decide) 9081 1024 (by decide)
    m9t04u_02_od7_g0_boxes rfl m9t04u_02_od7_g0_ok

private theorem m9t04u_02_od8_g0_0 :
    m9t04u_02_odBoxOk 8
      ⟨10389, 10413, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od8_g0_1 :
    m9t04u_02_odBoxOk 8
      ⟨10413, 10437, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private def m9t04u_02_od8_g0_boxes : List OddFastBox :=
  [⟨10389, 10413, 1024, 38, 11, 1, false⟩, ⟨10413, 10437, 1024, 38, 11, 1, false⟩]
private theorem m9t04u_02_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 8 48 1 10437 1024 10389 1024 m9t04u_02_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t04u_02_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t04u_02_od8_g0 :
    OnRect 2066 2068 5568 5569 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t04u_02_alpha 48 1 8
        10389 1024 10437 1024) :=
  m9t04u_02_gOddSeg 8 10389 1024 (by decide) 10437 1024 (by decide)
    m9t04u_02_od8_g0_boxes rfl m9t04u_02_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
