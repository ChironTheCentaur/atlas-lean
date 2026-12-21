/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T700baCore

/-!
# Tile-level gap boxes for `m7hr2t7_00ba` (windows the parent `pcp051` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7hr2t7_00ba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7hr2t7_00ba_m11 m7hr2t7_00ba_m12 m7hr2t7_00ba_m22
      m7hr2t7_00ba_m11Col m7hr2t7_00ba_m12Col m7hr2t7_00ba_m22Col
      m7hr2t7_00ba_hsI m7hr2t7_00ba_hσI m7hr2t7_00ba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4117 4120 10986 10991 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7hr2t7_00ba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7hr2t7_00ba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7hr2t7_00ba_m11 m7hr2t7_00ba_m12 m7hr2t7_00ba_m22
    m7hr2t7_00ba_m11Col m7hr2t7_00ba_m12Col m7hr2t7_00ba_m22Col
    (by decide) (by decide) (by decide) m7hr2t7_00ba_mat_ok
    m7hr2t7_00ba_m11Col_ok m7hr2t7_00ba_m12Col_ok m7hr2t7_00ba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7hr2t7_00ba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7hr2t7_00ba_pPos m7hr2t7_00ba_pNeg
      m7hr2t7_00ba_pPosCol m7hr2t7_00ba_pNegCol
      4117 4120 10986 10991 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4117 4120 10986 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2t7_00ba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7hr2t7_00ba_δ0I.Mem s35_scale
      (((10986 + 10991 - (4117 + 4120) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7hr2t7_00ba_hδI.Mem s35_scale
      (((10991 - 10986 + (4120 - 4117) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7hr2t7_00ba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7hr2t7_00ba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7hr2t7_00ba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7hr2t7_00ba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7hr2t7_00ba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7hr2t7_00ba_psi_ok
    m7hr2t7_00ba_pPosCol_ok m7hr2t7_00ba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7hr2t7_00ba_ev4_g0_0 :
    m7hr2t7_00ba_evBoxOk 4
      ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_ev4_g0_1 :
    m7hr2t7_00ba_evBoxOk 4
      ⟨1281, 1283, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_ev4_g0_2 :
    m7hr2t7_00ba_evBoxOk 4
      ⟨1283, 1284, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private def m7hr2t7_00ba_ev4_g0_boxes : List EvenFastBox :=
  [⟨1280, 1281, 256, 26, 7, 1⟩, ⟨1281, 1283, 256, 22, 5, 1⟩, ⟨1283, 1284, 256, 26, 5, 1⟩]
private theorem m7hr2t7_00ba_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00ba_m11 m7hr2t7_00ba_m12 m7hr2t7_00ba_m22
      m7hr2t7_00ba_m11Col m7hr2t7_00ba_m12Col m7hr2t7_00ba_m22Col
      m7hr2t7_00ba_hsI m7hr2t7_00ba_hσI m7hr2t7_00ba_heI
      4 48 1 1284 256 1280 256 m7hr2t7_00ba_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7hr2t7_00ba_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hr2t7_00ba_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hr2t7_00ba_ev4_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m7hr2t7_00ba_ev4_g0 :
    OnRect 4117 4120 10986 10991 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7hr2t7_00ba_alpha 48 1 4
        1280 256 1284 256) :=
  m7hr2t7_00ba_gEvenSeg 4 1280 256 (by decide) 1284 256 (by decide)
    m7hr2t7_00ba_ev4_g0_boxes rfl m7hr2t7_00ba_ev4_g0_ok

private theorem m7hr2t7_00ba_ev6_g0_0 :
    m7hr2t7_00ba_evBoxOk 6
      ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_ev6_g0_1 :
    m7hr2t7_00ba_evBoxOk 6
      ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_ev6_g0_2 :
    m7hr2t7_00ba_evBoxOk 6
      ⟨1795, 1796, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private def m7hr2t7_00ba_ev6_g0_boxes : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 7, 1⟩, ⟨1793, 1795, 256, 21, 6, 1⟩, ⟨1795, 1796, 256, 25, 6, 1⟩]
private theorem m7hr2t7_00ba_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00ba_m11 m7hr2t7_00ba_m12 m7hr2t7_00ba_m22
      m7hr2t7_00ba_m11Col m7hr2t7_00ba_m12Col m7hr2t7_00ba_m22Col
      m7hr2t7_00ba_hsI m7hr2t7_00ba_hσI m7hr2t7_00ba_heI
      6 48 1 1796 256 1792 256 m7hr2t7_00ba_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7hr2t7_00ba_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hr2t7_00ba_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hr2t7_00ba_ev6_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m7hr2t7_00ba_ev6_g0 :
    OnRect 4117 4120 10986 10991 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7hr2t7_00ba_alpha 48 1 6
        1792 256 1796 256) :=
  m7hr2t7_00ba_gEvenSeg 6 1792 256 (by decide) 1796 256 (by decide)
    m7hr2t7_00ba_ev6_g0_boxes rfl m7hr2t7_00ba_ev6_g0_ok

private theorem m7hr2t7_00ba_od0_g0_0 :
    m7hr2t7_00ba_odBoxOk 0
      ⟨1813, 1823, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od0_g0_1 :
    m7hr2t7_00ba_odBoxOk 0
      ⟨1823, 1833, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m7hr2t7_00ba_od0_g0_boxes : List OddFastBox :=
  [⟨1813, 1823, 256, 41, 11, 1, false⟩, ⟨1823, 1833, 256, 41, 11, 1, false⟩]
private theorem m7hr2t7_00ba_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00ba_pPos m7hr2t7_00ba_pNeg m7hr2t7_00ba_pPosCol m7hr2t7_00ba_pNegCol
      4117 4120 10986 10991 8000 0 48 1 1833 256 1813 256 m7hr2t7_00ba_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2t7_00ba_od0_g0 :
    OnRect 4117 4120 10986 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2t7_00ba_alpha 48 1 0
        1813 256 1833 256) :=
  m7hr2t7_00ba_gOddSeg 0 1813 256 (by decide) 1833 256 (by decide)
    m7hr2t7_00ba_od0_g0_boxes rfl m7hr2t7_00ba_od0_g0_ok

private theorem m7hr2t7_00ba_od2_g0_0 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3649, 3665, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_1 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3665, 3681, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_2 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3681, 3689, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_3 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3689, 3697, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_4 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3697, 3705, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_5 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3705, 3713, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_6 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3713, 3721, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_7 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3721, 3729, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_8 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3729, 3737, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_9 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3737, 3745, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_10 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3745, 3753, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_11 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3753, 3761, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_12 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3761, 3769, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_13 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3769, 3777, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_14 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3777, 3785, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_15 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3785, 3793, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_16 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3793, 3801, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_17 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3801, 3809, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_18 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3809, 3817, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_19 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3817, 3825, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_20 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3825, 3833, 1024, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_21 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3833, 3841, 1024, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_22 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3841, 3845, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_23 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3845, 3849, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_24 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3849, 3853, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_25 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3853, 3857, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_26 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3857, 3861, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_27 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3861, 3865, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_28 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3865, 3869, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_29 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3869, 3877, 1024, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_30 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3877, 3885, 1024, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_31 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3885, 3893, 1024, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_32 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3893, 3901, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_33 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3901, 3909, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_34 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3909, 3917, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_35 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3917, 3925, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_36 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3925, 3933, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_37 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3933, 3941, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_38 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3941, 3949, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_39 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3949, 3957, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_40 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3957, 3965, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_41 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3965, 3973, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_42 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3973, 3981, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_43 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3981, 3989, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_44 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3989, 3997, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_45 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨3997, 4005, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_46 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4005, 4013, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_47 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4013, 4021, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_48 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4021, 4029, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_49 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4029, 4037, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_50 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4037, 4045, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_51 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4045, 4053, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_52 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4053, 4061, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_53 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4061, 4069, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_54 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4069, 4077, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_55 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4077, 4085, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_56 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4085, 4093, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_57 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4093, 4101, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_58 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4101, 4109, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_59 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4109, 4117, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_60 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4117, 4125, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_61 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4125, 4133, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_62 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4133, 4141, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_63 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4141, 4149, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_64 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4149, 4157, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_65 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4157, 4165, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_66 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4165, 4173, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_67 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4173, 4181, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_68 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4181, 4189, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_69 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4189, 4197, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_70 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4197, 4205, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_71 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4205, 4213, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_72 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4213, 4221, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_73 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4221, 4229, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_74 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4229, 4237, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_75 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4237, 4253, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_76 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4253, 4269, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_77 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4269, 4285, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_78 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4285, 4301, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_79 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4301, 4317, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_80 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4317, 4333, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_81 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4333, 4349, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_82 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4349, 4365, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_83 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4365, 4381, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_84 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4381, 4397, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_85 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4397, 4413, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_86 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4413, 4429, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_87 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4429, 4445, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_88 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4445, 4461, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_89 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4461, 4477, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_90 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4477, 4493, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_91 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4493, 4509, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_92 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4509, 4525, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_93 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4525, 4541, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_94 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4541, 4557, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_95 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4557, 4573, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_96 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4573, 4589, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_97 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4589, 4605, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_98 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4605, 4621, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_99 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4621, 4637, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_100 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4637, 4653, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_101 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4653, 4669, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_102 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4669, 4685, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_103 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4685, 4701, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_104 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4701, 4717, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_105 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4717, 4733, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_106 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4733, 4749, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_107 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4749, 4765, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od2_g0_108 :
    m7hr2t7_00ba_odBoxOk 2
      ⟨4765, 4785, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m7hr2t7_00ba_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3649, 3665, 1024, 45, 15, 1, false⟩, ⟨3665, 3681, 1024, 45, 15, 1, false⟩,
   ⟨3681, 3689, 1024, 45, 13, 1, false⟩, ⟨3689, 3697, 1024, 45, 13, 1, false⟩,
   ⟨3697, 3705, 1024, 45, 13, 1, false⟩, ⟨3705, 3713, 1024, 45, 13, 1, false⟩,
   ⟨3713, 3721, 1024, 45, 13, 1, false⟩, ⟨3721, 3729, 1024, 45, 14, 1, false⟩,
   ⟨3729, 3737, 1024, 45, 14, 1, false⟩, ⟨3737, 3745, 1024, 45, 14, 1, false⟩,
   ⟨3745, 3753, 1024, 45, 14, 1, false⟩, ⟨3753, 3761, 1024, 45, 14, 1, false⟩,
   ⟨3761, 3769, 1024, 45, 14, 1, false⟩, ⟨3769, 3777, 1024, 45, 15, 1, false⟩,
   ⟨3777, 3785, 1024, 45, 15, 1, false⟩, ⟨3785, 3793, 1024, 45, 15, 1, false⟩,
   ⟨3793, 3801, 1024, 45, 15, 1, false⟩, ⟨3801, 3809, 1024, 45, 15, 1, false⟩,
   ⟨3809, 3817, 1024, 45, 16, 1, false⟩, ⟨3817, 3825, 1024, 45, 16, 1, false⟩,
   ⟨3825, 3833, 1024, 45, 17, 1, false⟩, ⟨3833, 3841, 1024, 45, 17, 1, false⟩,
   ⟨3841, 3845, 1024, 51, 15, 1, false⟩, ⟨3845, 3849, 1024, 51, 15, 1, false⟩,
   ⟨3849, 3853, 1024, 51, 15, 1, false⟩, ⟨3853, 3857, 1024, 51, 15, 1, false⟩,
   ⟨3857, 3861, 1024, 51, 15, 1, false⟩, ⟨3861, 3865, 1024, 51, 15, 1, false⟩,
   ⟨3865, 3869, 1024, 51, 15, 1, false⟩, ⟨3869, 3877, 1024, 45, 17, 1, false⟩,
   ⟨3877, 3885, 1024, 45, 17, 1, false⟩, ⟨3885, 3893, 1024, 45, 17, 1, false⟩,
   ⟨3893, 3901, 1024, 45, 16, 1, false⟩, ⟨3901, 3909, 1024, 45, 16, 1, false⟩,
   ⟨3909, 3917, 1024, 45, 16, 1, false⟩, ⟨3917, 3925, 1024, 45, 15, 1, false⟩,
   ⟨3925, 3933, 1024, 45, 15, 1, false⟩, ⟨3933, 3941, 1024, 45, 15, 1, false⟩,
   ⟨3941, 3949, 1024, 45, 15, 1, false⟩, ⟨3949, 3957, 1024, 45, 15, 1, false⟩,
   ⟨3957, 3965, 1024, 45, 15, 1, false⟩, ⟨3965, 3973, 1024, 45, 15, 1, false⟩,
   ⟨3973, 3981, 1024, 45, 15, 1, false⟩, ⟨3981, 3989, 1024, 45, 14, 1, false⟩,
   ⟨3989, 3997, 1024, 45, 14, 1, false⟩, ⟨3997, 4005, 1024, 45, 14, 1, false⟩,
   ⟨4005, 4013, 1024, 45, 14, 1, false⟩, ⟨4013, 4021, 1024, 45, 14, 1, false⟩,
   ⟨4021, 4029, 1024, 45, 14, 1, false⟩, ⟨4029, 4037, 1024, 45, 14, 1, false⟩,
   ⟨4037, 4045, 1024, 45, 14, 1, false⟩, ⟨4045, 4053, 1024, 45, 14, 1, false⟩,
   ⟨4053, 4061, 1024, 45, 14, 1, false⟩, ⟨4061, 4069, 1024, 45, 14, 1, false⟩,
   ⟨4069, 4077, 1024, 45, 14, 1, false⟩, ⟨4077, 4085, 1024, 45, 14, 1, false⟩,
   ⟨4085, 4093, 1024, 45, 14, 1, false⟩, ⟨4093, 4101, 1024, 45, 14, 1, false⟩,
   ⟨4101, 4109, 1024, 44, 13, 1, false⟩, ⟨4109, 4117, 1024, 44, 13, 1, false⟩]
private def m7hr2t7_00ba_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4117, 4125, 1024, 44, 13, 1, false⟩, ⟨4125, 4133, 1024, 44, 13, 1, false⟩,
   ⟨4133, 4141, 1024, 44, 13, 1, false⟩, ⟨4141, 4149, 1024, 44, 13, 1, false⟩,
   ⟨4149, 4157, 1024, 44, 13, 1, false⟩, ⟨4157, 4165, 1024, 44, 13, 1, false⟩,
   ⟨4165, 4173, 1024, 44, 13, 1, false⟩, ⟨4173, 4181, 1024, 44, 13, 1, false⟩,
   ⟨4181, 4189, 1024, 44, 13, 1, false⟩, ⟨4189, 4197, 1024, 44, 13, 1, false⟩,
   ⟨4197, 4205, 1024, 44, 13, 1, false⟩, ⟨4205, 4213, 1024, 44, 13, 1, false⟩,
   ⟨4213, 4221, 1024, 44, 13, 1, false⟩, ⟨4221, 4229, 1024, 44, 13, 1, false⟩,
   ⟨4229, 4237, 1024, 44, 13, 1, false⟩, ⟨4237, 4253, 1024, 44, 16, 1, false⟩,
   ⟨4253, 4269, 1024, 44, 15, 1, false⟩, ⟨4269, 4285, 1024, 44, 15, 1, false⟩,
   ⟨4285, 4301, 1024, 44, 15, 1, false⟩, ⟨4301, 4317, 1024, 44, 15, 1, false⟩,
   ⟨4317, 4333, 1024, 44, 15, 1, false⟩, ⟨4333, 4349, 1024, 44, 15, 1, false⟩,
   ⟨4349, 4365, 1024, 44, 15, 1, false⟩, ⟨4365, 4381, 1024, 44, 15, 1, false⟩,
   ⟨4381, 4397, 1024, 44, 15, 1, false⟩, ⟨4397, 4413, 1024, 44, 14, 1, false⟩,
   ⟨4413, 4429, 1024, 44, 14, 1, false⟩, ⟨4429, 4445, 1024, 44, 14, 1, false⟩,
   ⟨4445, 4461, 1024, 44, 14, 1, false⟩, ⟨4461, 4477, 1024, 44, 14, 1, false⟩,
   ⟨4477, 4493, 1024, 44, 14, 1, false⟩, ⟨4493, 4509, 1024, 44, 13, 1, false⟩,
   ⟨4509, 4525, 1024, 44, 13, 1, false⟩, ⟨4525, 4541, 1024, 44, 13, 1, false⟩,
   ⟨4541, 4557, 1024, 44, 13, 1, false⟩, ⟨4557, 4573, 1024, 44, 13, 1, false⟩,
   ⟨4573, 4589, 1024, 44, 13, 1, false⟩, ⟨4589, 4605, 1024, 44, 13, 1, false⟩,
   ⟨4605, 4621, 1024, 44, 13, 1, false⟩, ⟨4621, 4637, 1024, 44, 13, 1, false⟩,
   ⟨4637, 4653, 1024, 44, 13, 1, false⟩, ⟨4653, 4669, 1024, 44, 12, 1, false⟩,
   ⟨4669, 4685, 1024, 44, 12, 1, false⟩, ⟨4685, 4701, 1024, 44, 12, 1, false⟩,
   ⟨4701, 4717, 1024, 44, 12, 1, false⟩, ⟨4717, 4733, 1024, 44, 12, 1, false⟩,
   ⟨4733, 4749, 1024, 44, 12, 1, false⟩, ⟨4749, 4765, 1024, 44, 12, 1, false⟩,
   ⟨4765, 4785, 1024, 44, 12, 1, false⟩]
private def m7hr2t7_00ba_od2_g0_boxes : List OddFastBox :=
  m7hr2t7_00ba_od2_g0_boxes_c0 ++ m7hr2t7_00ba_od2_g0_boxes_c1
private theorem m7hr2t7_00ba_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00ba_pPos m7hr2t7_00ba_pNeg m7hr2t7_00ba_pPosCol m7hr2t7_00ba_pNegCol
      4117 4120 10986 10991 8000 2 48 1 4785 1024
      4117 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00ba_pPos m7hr2t7_00ba_pNeg m7hr2t7_00ba_pPosCol m7hr2t7_00ba_pNegCol
      4117 4120 10986 10991 8000 2 48 1 4785 1024
      3649 1024 (m7hr2t7_00ba_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_59 <|
  hr
private theorem m7hr2t7_00ba_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00ba_pPos m7hr2t7_00ba_pNeg m7hr2t7_00ba_pPosCol m7hr2t7_00ba_pNegCol
      4117 4120 10986 10991 8000 2 48 1 4785 1024
      4117 1024 m7hr2t7_00ba_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od2_g0_108 <|
  checkOddSegFast_nil (by decide)
private theorem m7hr2t7_00ba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00ba_pPos m7hr2t7_00ba_pNeg m7hr2t7_00ba_pPosCol m7hr2t7_00ba_pNegCol
      4117 4120 10986 10991 8000 2 48 1 4785 1024
      3649 1024 m7hr2t7_00ba_od2_g0_boxes = true :=
  m7hr2t7_00ba_od2_g0_ok_s0 <|
  m7hr2t7_00ba_od2_g0_ok_last

private theorem m7hr2t7_00ba_od2_g0 :
    OnRect 4117 4120 10986 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2t7_00ba_alpha 48 1 2
        3649 1024 4785 1024) :=
  m7hr2t7_00ba_gOddSeg 2 3649 1024 (by decide) 4785 1024 (by decide)
    m7hr2t7_00ba_od2_g0_boxes rfl m7hr2t7_00ba_od2_g0_ok

private theorem m7hr2t7_00ba_od3_g0_0 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨4560, 4579, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_1 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨4579, 4598, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_2 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨4598, 4617, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_3 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9234, 9253, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_4 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9253, 9272, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_5 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9272, 9291, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_6 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9291, 9310, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_7 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9310, 9329, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_8 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9329, 9348, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_9 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9348, 9367, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_10 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9367, 9386, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_11 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9386, 9405, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_12 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9405, 9424, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_13 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9424, 9443, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_14 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9443, 9462, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_15 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9462, 9481, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_16 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9481, 9500, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_17 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9500, 9519, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_18 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9519, 9538, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_19 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9538, 9557, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_20 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9557, 9576, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_21 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9576, 9595, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_22 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9595, 9614, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_23 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9614, 9633, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_24 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9633, 9652, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_25 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9652, 9671, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_26 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨9671, 9690, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od3_g0_27 :
    m7hr2t7_00ba_odBoxOk 3
      ⟨4845, 4864, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private def m7hr2t7_00ba_od3_g0_boxes : List OddFastBox :=
  [⟨4560, 4579, 1024, 44, 13, 1, true⟩, ⟨4579, 4598, 1024, 44, 14, 1, true⟩,
   ⟨4598, 4617, 1024, 44, 14, 1, true⟩, ⟨9234, 9253, 2048, 44, 14, 1, false⟩,
   ⟨9253, 9272, 2048, 44, 14, 1, false⟩, ⟨9272, 9291, 2048, 44, 14, 1, false⟩,
   ⟨9291, 9310, 2048, 44, 14, 1, false⟩, ⟨9310, 9329, 2048, 44, 14, 1, false⟩,
   ⟨9329, 9348, 2048, 44, 15, 1, false⟩, ⟨9348, 9367, 2048, 44, 15, 1, false⟩,
   ⟨9367, 9386, 2048, 44, 15, 1, false⟩, ⟨9386, 9405, 2048, 44, 16, 1, false⟩,
   ⟨9405, 9424, 2048, 44, 16, 1, false⟩, ⟨9424, 9443, 2048, 44, 16, 1, false⟩,
   ⟨9443, 9462, 2048, 44, 16, 1, false⟩, ⟨9462, 9481, 2048, 44, 15, 1, false⟩,
   ⟨9481, 9500, 2048, 44, 15, 1, false⟩, ⟨9500, 9519, 2048, 44, 14, 1, false⟩,
   ⟨9519, 9538, 2048, 44, 14, 1, false⟩, ⟨9538, 9557, 2048, 44, 14, 1, false⟩,
   ⟨9557, 9576, 2048, 44, 14, 1, false⟩, ⟨9576, 9595, 2048, 44, 14, 1, false⟩,
   ⟨9595, 9614, 2048, 44, 13, 1, false⟩, ⟨9614, 9633, 2048, 44, 13, 1, false⟩,
   ⟨9633, 9652, 2048, 44, 13, 1, false⟩, ⟨9652, 9671, 2048, 44, 13, 1, false⟩,
   ⟨9671, 9690, 2048, 44, 13, 1, false⟩, ⟨4845, 4864, 1024, 44, 15, 1, false⟩]
private theorem m7hr2t7_00ba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00ba_pPos m7hr2t7_00ba_pNeg m7hr2t7_00ba_pPosCol m7hr2t7_00ba_pNegCol
      4117 4120 10986 10991 8000 3 48 1 4864 1024 4560 1024 m7hr2t7_00ba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od3_g0_27 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2t7_00ba_od3_g0 :
    OnRect 4117 4120 10986 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2t7_00ba_alpha 48 1 3
        4560 1024 4864 1024) :=
  m7hr2t7_00ba_gOddSeg 3 4560 1024 (by decide) 4864 1024 (by decide)
    m7hr2t7_00ba_od3_g0_boxes rfl m7hr2t7_00ba_od3_g0_ok

private theorem m7hr2t7_00ba_od4_g0_0 :
    m7hr2t7_00ba_odBoxOk 4
      ⟨6203, 6227, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od4_g0_1 :
    m7hr2t7_00ba_odBoxOk 4
      ⟨6227, 6251, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od4_g0_2 :
    m7hr2t7_00ba_odBoxOk 4
      ⟨6251, 6275, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od4_g0_3 :
    m7hr2t7_00ba_odBoxOk 4
      ⟨6275, 6299, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m7hr2t7_00ba_od4_g0_boxes : List OddFastBox :=
  [⟨6203, 6227, 1024, 42, 13, 1, false⟩, ⟨6227, 6251, 1024, 42, 15, 1, false⟩,
   ⟨6251, 6275, 1024, 42, 14, 1, false⟩, ⟨6275, 6299, 1024, 42, 13, 1, false⟩]
private theorem m7hr2t7_00ba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00ba_pPos m7hr2t7_00ba_pNeg m7hr2t7_00ba_pPosCol m7hr2t7_00ba_pNegCol
      4117 4120 10986 10991 8000 4 48 1 6299 1024 6203 1024 m7hr2t7_00ba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od4_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2t7_00ba_od4_g0 :
    OnRect 4117 4120 10986 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2t7_00ba_alpha 48 1 4
        6203 1024 6299 1024) :=
  m7hr2t7_00ba_gOddSeg 4 6203 1024 (by decide) 6299 1024 (by decide)
    m7hr2t7_00ba_od4_g0_boxes rfl m7hr2t7_00ba_od4_g0_ok

private theorem m7hr2t7_00ba_od5_g0_0 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨3229, 3241, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_g0_1 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨3241, 3253, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_g0_2 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨3253, 3265, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_g0_3 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨3265, 3277, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private def m7hr2t7_00ba_od5_g0_boxes : List OddFastBox :=
  [⟨3229, 3241, 512, 42, 12, 1, true⟩, ⟨3241, 3253, 512, 42, 13, 1, true⟩,
   ⟨3253, 3265, 512, 42, 13, 1, true⟩, ⟨3265, 3277, 512, 42, 13, 1, true⟩]
private theorem m7hr2t7_00ba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00ba_pPos m7hr2t7_00ba_pNeg m7hr2t7_00ba_pPosCol m7hr2t7_00ba_pNegCol
      4117 4120 10986 10991 8000 5 48 1 3277 512 3229 512 m7hr2t7_00ba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2t7_00ba_od5_g0 :
    OnRect 4117 4120 10986 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2t7_00ba_alpha 48 1 5
        3229 512 3277 512) :=
  m7hr2t7_00ba_gOddSeg 5 3229 512 (by decide) 3277 512 (by decide)
    m7hr2t7_00ba_od5_g0_boxes rfl m7hr2t7_00ba_od5_g0_ok

private theorem m7hr2t7_00ba_od5_g1_0 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨3515, 3521, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_g1_1 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨3521, 3527, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_g1_2 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨3527, 3533, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_g1_3 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨3533, 3539, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_g1_4 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨3539, 3545, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_g1_5 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨3545, 3551, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_g1_6 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨3551, 3557, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_g1_7 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨3557, 3563, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m7hr2t7_00ba_od5_g1_boxes : List OddFastBox :=
  [⟨3515, 3521, 512, 42, 13, 1, false⟩, ⟨3521, 3527, 512, 42, 13, 1, false⟩,
   ⟨3527, 3533, 512, 42, 13, 1, false⟩, ⟨3533, 3539, 512, 42, 14, 1, false⟩,
   ⟨3539, 3545, 512, 42, 14, 1, false⟩, ⟨3545, 3551, 512, 42, 13, 1, false⟩,
   ⟨3551, 3557, 512, 42, 13, 1, false⟩, ⟨3557, 3563, 512, 42, 12, 1, false⟩]
private theorem m7hr2t7_00ba_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00ba_pPos m7hr2t7_00ba_pNeg m7hr2t7_00ba_pPosCol m7hr2t7_00ba_pNegCol
      4117 4120 10986 10991 8000 5 48 1 3563 512 3515 512 m7hr2t7_00ba_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_g1_7 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2t7_00ba_od5_g1 :
    OnRect 4117 4120 10986 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2t7_00ba_alpha 48 1 5
        3515 512 3563 512) :=
  m7hr2t7_00ba_gOddSeg 5 3515 512 (by decide) 3563 512 (by decide)
    m7hr2t7_00ba_od5_g1_boxes rfl m7hr2t7_00ba_od5_g1_ok

private theorem m7hr2t7_00ba_od6_g0_0 :
    m7hr2t7_00ba_odBoxOk 6
      ⟨7887, 7903, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od6_g0_1 :
    m7hr2t7_00ba_odBoxOk 6
      ⟨7903, 7919, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od6_g0_2 :
    m7hr2t7_00ba_odBoxOk 6
      ⟨7919, 7935, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od6_g0_3 :
    m7hr2t7_00ba_odBoxOk 6
      ⟨7935, 7951, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m7hr2t7_00ba_od6_g0_boxes : List OddFastBox :=
  [⟨7887, 7903, 1024, 41, 12, 1, false⟩, ⟨7903, 7919, 1024, 41, 12, 1, false⟩,
   ⟨7919, 7935, 1024, 41, 12, 1, false⟩, ⟨7935, 7951, 1024, 41, 11, 1, false⟩]
private theorem m7hr2t7_00ba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00ba_pPos m7hr2t7_00ba_pNeg m7hr2t7_00ba_pPosCol m7hr2t7_00ba_pNegCol
      4117 4120 10986 10991 8000 6 48 1 7951 1024 7887 1024 m7hr2t7_00ba_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2t7_00ba_od6_g0 :
    OnRect 4117 4120 10986 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2t7_00ba_alpha 48 1 6
        7887 1024 7951 1024) :=
  m7hr2t7_00ba_gOddSeg 6 7887 1024 (by decide) 7951 1024 (by decide)
    m7hr2t7_00ba_od6_g0_boxes rfl m7hr2t7_00ba_od6_g0_ok

private theorem m7hr2t7_00ba_od8_g0_0 :
    m7hr2t7_00ba_odBoxOk 8
      ⟨5195, 5211, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od8_g0_1 :
    m7hr2t7_00ba_odBoxOk 8
      ⟨5211, 5227, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private def m7hr2t7_00ba_od8_g0_boxes : List OddFastBox :=
  [⟨5195, 5211, 512, 38, 10, 1, false⟩, ⟨5211, 5227, 512, 38, 10, 1, false⟩]
private theorem m7hr2t7_00ba_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00ba_pPos m7hr2t7_00ba_pNeg m7hr2t7_00ba_pPosCol m7hr2t7_00ba_pNegCol
      4117 4120 10986 10991 8000 8 48 1 5227 512 5195 512 m7hr2t7_00ba_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2t7_00ba_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2t7_00ba_od8_g0 :
    OnRect 4117 4120 10986 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2t7_00ba_alpha 48 1 8
        5195 512 5227 512) :=
  m7hr2t7_00ba_gOddSeg 8 5195 512 (by decide) 5227 512 (by decide)
    m7hr2t7_00ba_od8_g0_boxes rfl m7hr2t7_00ba_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
