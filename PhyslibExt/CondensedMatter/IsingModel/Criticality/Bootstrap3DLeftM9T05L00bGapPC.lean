/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T05L00bCore

/-!
# Tile-level gap boxes for `m9t05l_00b` (windows the parent `pcp000` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t05l_00b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t05l_00b_m11 m9t05l_00b_m12 m9t05l_00b_m22
      m9t05l_00b_m11Col m9t05l_00b_m12Col m9t05l_00b_m22Col
      m9t05l_00b_hsI m9t05l_00b_hσI m9t05l_00b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2067 2068 5569 5570 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t05l_00b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t05l_00b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t05l_00b_m11 m9t05l_00b_m12 m9t05l_00b_m22
    m9t05l_00b_m11Col m9t05l_00b_m12Col m9t05l_00b_m22Col
    (by decide) (by decide) (by decide) m9t05l_00b_mat_ok
    m9t05l_00b_m11Col_ok m9t05l_00b_m12Col_ok m9t05l_00b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t05l_00b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t05l_00b_pPos m9t05l_00b_pNeg
      m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2067 2068 5569 5570 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t05l_00b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t05l_00b_δ0I.Mem s35_scale
      (((5569 + 5570 - (2067 + 2068) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t05l_00b_hδI.Mem s35_scale
      (((5570 - 5569 + (2068 - 2067) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t05l_00b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t05l_00b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t05l_00b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t05l_00b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t05l_00b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t05l_00b_psi_ok
    m9t05l_00b_pPosCol_ok m9t05l_00b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t05l_00b_ev2_g0_0 :
    m9t05l_00b_evBoxOk 2
      ⟨768, 769, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_ev2_g0_1 :
    m9t05l_00b_evBoxOk 2
      ⟨769, 771, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_ev2_g0_2 :
    m9t05l_00b_evBoxOk 2
      ⟨771, 772, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private def m9t05l_00b_ev2_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 7, 1⟩, ⟨769, 771, 256, 23, 6, 1⟩, ⟨771, 772, 256, 27, 6, 1⟩]
private theorem m9t05l_00b_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_m11 m9t05l_00b_m12 m9t05l_00b_m22
      m9t05l_00b_m11Col m9t05l_00b_m12Col m9t05l_00b_m22Col
      m9t05l_00b_hsI m9t05l_00b_hσI m9t05l_00b_heI
      2 48 1 772 256 768 256 m9t05l_00b_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9t05l_00b_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t05l_00b_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t05l_00b_ev2_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m9t05l_00b_ev2_g0 :
    OnRect 2067 2068 5569 5570 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t05l_00b_alpha 48 1 2
        768 256 772 256) :=
  m9t05l_00b_gEvenSeg 2 768 256 (by decide) 772 256 (by decide)
    m9t05l_00b_ev2_g0_boxes rfl m9t05l_00b_ev2_g0_ok

private theorem m9t05l_00b_od0_g0_0 :
    m9t05l_00b_odBoxOk 0
      ⟨1719, 1722, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od0_g0_1 :
    m9t05l_00b_odBoxOk 0
      ⟨1722, 1725, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od0_g0_2 :
    m9t05l_00b_odBoxOk 0
      ⟨1725, 1728, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od0_g0_3 :
    m9t05l_00b_odBoxOk 0
      ⟨1728, 1731, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t05l_00b_od0_g0_boxes : List OddFastBox :=
  [⟨1719, 1722, 256, 42, 12, 1, false⟩, ⟨1722, 1725, 256, 42, 13, 1, false⟩,
   ⟨1725, 1728, 256, 42, 12, 1, false⟩, ⟨1728, 1731, 256, 42, 12, 1, false⟩]
private theorem m9t05l_00b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 0 48 1 1731 256 1719 256 m9t05l_00b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od0_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9t05l_00b_od0_g0 :
    OnRect 2067 2068 5569 5570 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t05l_00b_alpha 48 1 0
        1719 256 1731 256) :=
  m9t05l_00b_gOddSeg 0 1719 256 (by decide) 1731 256 (by decide)
    m9t05l_00b_od0_g0_boxes rfl m9t05l_00b_od0_g0_ok

private theorem m9t05l_00b_od2_g0_0 :
    m9t05l_00b_odBoxOk 2
      ⟨4005, 4021, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_1 :
    m9t05l_00b_odBoxOk 2
      ⟨4021, 4037, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_2 :
    m9t05l_00b_odBoxOk 2
      ⟨4037, 4053, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_3 :
    m9t05l_00b_odBoxOk 2
      ⟨4053, 4061, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_4 :
    m9t05l_00b_odBoxOk 2
      ⟨4061, 4069, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_5 :
    m9t05l_00b_odBoxOk 2
      ⟨4069, 4077, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_6 :
    m9t05l_00b_odBoxOk 2
      ⟨4077, 4085, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_7 :
    m9t05l_00b_odBoxOk 2
      ⟨4085, 4093, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_8 :
    m9t05l_00b_odBoxOk 2
      ⟨4093, 4101, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_9 :
    m9t05l_00b_odBoxOk 2
      ⟨4101, 4109, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_10 :
    m9t05l_00b_odBoxOk 2
      ⟨4109, 4117, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_11 :
    m9t05l_00b_odBoxOk 2
      ⟨4117, 4125, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_12 :
    m9t05l_00b_odBoxOk 2
      ⟨4125, 4133, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_13 :
    m9t05l_00b_odBoxOk 2
      ⟨4133, 4141, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_14 :
    m9t05l_00b_odBoxOk 2
      ⟨4141, 4149, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_15 :
    m9t05l_00b_odBoxOk 2
      ⟨4149, 4157, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_16 :
    m9t05l_00b_odBoxOk 2
      ⟨4157, 4165, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_17 :
    m9t05l_00b_odBoxOk 2
      ⟨4165, 4173, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_18 :
    m9t05l_00b_odBoxOk 2
      ⟨4173, 4181, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_19 :
    m9t05l_00b_odBoxOk 2
      ⟨4181, 4189, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_20 :
    m9t05l_00b_odBoxOk 2
      ⟨4189, 4197, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_21 :
    m9t05l_00b_odBoxOk 2
      ⟨4197, 4205, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_22 :
    m9t05l_00b_odBoxOk 2
      ⟨4205, 4213, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_23 :
    m9t05l_00b_odBoxOk 2
      ⟨4213, 4221, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_24 :
    m9t05l_00b_odBoxOk 2
      ⟨4221, 4229, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_25 :
    m9t05l_00b_odBoxOk 2
      ⟨4229, 4237, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_26 :
    m9t05l_00b_odBoxOk 2
      ⟨4237, 4245, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_27 :
    m9t05l_00b_odBoxOk 2
      ⟨4245, 4253, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_28 :
    m9t05l_00b_odBoxOk 2
      ⟨4253, 4261, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_29 :
    m9t05l_00b_odBoxOk 2
      ⟨4261, 4269, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_30 :
    m9t05l_00b_odBoxOk 2
      ⟨4269, 4277, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_31 :
    m9t05l_00b_odBoxOk 2
      ⟨4277, 4285, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_32 :
    m9t05l_00b_odBoxOk 2
      ⟨4285, 4293, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_33 :
    m9t05l_00b_odBoxOk 2
      ⟨4293, 4301, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_34 :
    m9t05l_00b_odBoxOk 2
      ⟨4301, 4309, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_35 :
    m9t05l_00b_odBoxOk 2
      ⟨4309, 4317, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_36 :
    m9t05l_00b_odBoxOk 2
      ⟨4317, 4325, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_37 :
    m9t05l_00b_odBoxOk 2
      ⟨4325, 4333, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_38 :
    m9t05l_00b_odBoxOk 2
      ⟨4333, 4349, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_39 :
    m9t05l_00b_odBoxOk 2
      ⟨4349, 4365, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_40 :
    m9t05l_00b_odBoxOk 2
      ⟨4365, 4381, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_41 :
    m9t05l_00b_odBoxOk 2
      ⟨4381, 4397, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_42 :
    m9t05l_00b_odBoxOk 2
      ⟨4397, 4413, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_43 :
    m9t05l_00b_odBoxOk 2
      ⟨4413, 4429, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_44 :
    m9t05l_00b_odBoxOk 2
      ⟨4429, 4445, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_45 :
    m9t05l_00b_odBoxOk 2
      ⟨4445, 4461, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_46 :
    m9t05l_00b_odBoxOk 2
      ⟨4461, 4477, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_47 :
    m9t05l_00b_odBoxOk 2
      ⟨4477, 4493, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_48 :
    m9t05l_00b_odBoxOk 2
      ⟨4493, 4509, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_49 :
    m9t05l_00b_odBoxOk 2
      ⟨4509, 4525, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_50 :
    m9t05l_00b_odBoxOk 2
      ⟨4525, 4541, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_51 :
    m9t05l_00b_odBoxOk 2
      ⟨4541, 4557, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_52 :
    m9t05l_00b_odBoxOk 2
      ⟨4557, 4573, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_53 :
    m9t05l_00b_odBoxOk 2
      ⟨4573, 4589, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_54 :
    m9t05l_00b_odBoxOk 2
      ⟨4589, 4605, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_55 :
    m9t05l_00b_odBoxOk 2
      ⟨4605, 4621, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_56 :
    m9t05l_00b_odBoxOk 2
      ⟨4621, 4637, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_57 :
    m9t05l_00b_odBoxOk 2
      ⟨4637, 4653, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_58 :
    m9t05l_00b_odBoxOk 2
      ⟨4653, 4669, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_59 :
    m9t05l_00b_odBoxOk 2
      ⟨4669, 4685, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_60 :
    m9t05l_00b_odBoxOk 2
      ⟨4685, 4701, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_61 :
    m9t05l_00b_odBoxOk 2
      ⟨4701, 4717, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_62 :
    m9t05l_00b_odBoxOk 2
      ⟨4717, 4733, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_63 :
    m9t05l_00b_odBoxOk 2
      ⟨4733, 4749, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_64 :
    m9t05l_00b_odBoxOk 2
      ⟨4749, 4765, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_65 :
    m9t05l_00b_odBoxOk 2
      ⟨4765, 4781, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_66 :
    m9t05l_00b_odBoxOk 2
      ⟨4781, 4797, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_67 :
    m9t05l_00b_odBoxOk 2
      ⟨4797, 4813, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_68 :
    m9t05l_00b_odBoxOk 2
      ⟨4813, 4829, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_69 :
    m9t05l_00b_odBoxOk 2
      ⟨4829, 4845, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_70 :
    m9t05l_00b_odBoxOk 2
      ⟨4845, 4861, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_71 :
    m9t05l_00b_odBoxOk 2
      ⟨4861, 4877, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_72 :
    m9t05l_00b_odBoxOk 2
      ⟨4877, 4893, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_73 :
    m9t05l_00b_odBoxOk 2
      ⟨4893, 4909, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_74 :
    m9t05l_00b_odBoxOk 2
      ⟨4909, 4925, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_75 :
    m9t05l_00b_odBoxOk 2
      ⟨4925, 4941, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_76 :
    m9t05l_00b_odBoxOk 2
      ⟨4941, 4957, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_77 :
    m9t05l_00b_odBoxOk 2
      ⟨4957, 4973, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_78 :
    m9t05l_00b_odBoxOk 2
      ⟨4973, 4989, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_79 :
    m9t05l_00b_odBoxOk 2
      ⟨4989, 5005, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_80 :
    m9t05l_00b_odBoxOk 2
      ⟨5005, 5021, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_81 :
    m9t05l_00b_odBoxOk 2
      ⟨5021, 5037, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_82 :
    m9t05l_00b_odBoxOk 2
      ⟨5037, 5053, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_83 :
    m9t05l_00b_odBoxOk 2
      ⟨5053, 5069, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_84 :
    m9t05l_00b_odBoxOk 2
      ⟨5069, 5085, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_85 :
    m9t05l_00b_odBoxOk 2
      ⟨5085, 5101, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_86 :
    m9t05l_00b_odBoxOk 2
      ⟨5101, 5117, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_87 :
    m9t05l_00b_odBoxOk 2
      ⟨5117, 5133, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_88 :
    m9t05l_00b_odBoxOk 2
      ⟨5133, 5149, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_89 :
    m9t05l_00b_odBoxOk 2
      ⟨5149, 5165, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_90 :
    m9t05l_00b_odBoxOk 2
      ⟨5165, 5181, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_91 :
    m9t05l_00b_odBoxOk 2
      ⟨5181, 5197, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_92 :
    m9t05l_00b_odBoxOk 2
      ⟨5197, 5213, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_93 :
    m9t05l_00b_odBoxOk 2
      ⟨5213, 5229, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_94 :
    m9t05l_00b_odBoxOk 2
      ⟨5229, 5245, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_95 :
    m9t05l_00b_odBoxOk 2
      ⟨5245, 5261, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_96 :
    m9t05l_00b_odBoxOk 2
      ⟨5261, 5277, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_97 :
    m9t05l_00b_odBoxOk 2
      ⟨5277, 5293, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_98 :
    m9t05l_00b_odBoxOk 2
      ⟨5293, 5309, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_99 :
    m9t05l_00b_odBoxOk 2
      ⟨5309, 5325, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_100 :
    m9t05l_00b_odBoxOk 2
      ⟨5325, 5341, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_101 :
    m9t05l_00b_odBoxOk 2
      ⟨5341, 5357, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_102 :
    m9t05l_00b_odBoxOk 2
      ⟨5357, 5373, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_103 :
    m9t05l_00b_odBoxOk 2
      ⟨5373, 5389, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_104 :
    m9t05l_00b_odBoxOk 2
      ⟨5389, 5405, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_105 :
    m9t05l_00b_odBoxOk 2
      ⟨5405, 5421, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_106 :
    m9t05l_00b_odBoxOk 2
      ⟨5421, 5437, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_107 :
    m9t05l_00b_odBoxOk 2
      ⟨5437, 5453, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_108 :
    m9t05l_00b_odBoxOk 2
      ⟨5453, 5469, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_109 :
    m9t05l_00b_odBoxOk 2
      ⟨5469, 5485, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_110 :
    m9t05l_00b_odBoxOk 2
      ⟨5485, 5501, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_111 :
    m9t05l_00b_odBoxOk 2
      ⟨5501, 5517, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_112 :
    m9t05l_00b_odBoxOk 2
      ⟨5517, 5533, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_113 :
    m9t05l_00b_odBoxOk 2
      ⟨5533, 5549, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_114 :
    m9t05l_00b_odBoxOk 2
      ⟨5549, 5565, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_115 :
    m9t05l_00b_odBoxOk 2
      ⟨5565, 5581, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_116 :
    m9t05l_00b_odBoxOk 2
      ⟨5581, 5597, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_117 :
    m9t05l_00b_odBoxOk 2
      ⟨5597, 5613, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_118 :
    m9t05l_00b_odBoxOk 2
      ⟨5613, 5629, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_119 :
    m9t05l_00b_odBoxOk 2
      ⟨5629, 5645, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_120 :
    m9t05l_00b_odBoxOk 2
      ⟨5645, 5661, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_121 :
    m9t05l_00b_odBoxOk 2
      ⟨5661, 5677, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_122 :
    m9t05l_00b_odBoxOk 2
      ⟨5677, 5693, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_123 :
    m9t05l_00b_odBoxOk 2
      ⟨5693, 5709, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_124 :
    m9t05l_00b_odBoxOk 2
      ⟨5709, 5725, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_125 :
    m9t05l_00b_odBoxOk 2
      ⟨5725, 5741, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_126 :
    m9t05l_00b_odBoxOk 2
      ⟨5741, 5757, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_127 :
    m9t05l_00b_odBoxOk 2
      ⟨5757, 5773, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_128 :
    m9t05l_00b_odBoxOk 2
      ⟨5773, 5789, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_129 :
    m9t05l_00b_odBoxOk 2
      ⟨5789, 5805, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_130 :
    m9t05l_00b_odBoxOk 2
      ⟨5805, 5821, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_131 :
    m9t05l_00b_odBoxOk 2
      ⟨5821, 5837, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_132 :
    m9t05l_00b_odBoxOk 2
      ⟨5837, 5853, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_133 :
    m9t05l_00b_odBoxOk 2
      ⟨5853, 5869, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_134 :
    m9t05l_00b_odBoxOk 2
      ⟨5869, 5885, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_135 :
    m9t05l_00b_odBoxOk 2
      ⟨5885, 5897, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od2_g0_136 :
    m9t05l_00b_odBoxOk 2
      ⟨5897, 5909, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t05l_00b_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨4005, 4021, 1024, 45, 14, 1, false⟩, ⟨4021, 4037, 1024, 45, 14, 1, false⟩,
   ⟨4037, 4053, 1024, 45, 15, 1, false⟩, ⟨4053, 4061, 1024, 45, 13, 1, false⟩,
   ⟨4061, 4069, 1024, 45, 13, 1, false⟩, ⟨4069, 4077, 1024, 45, 13, 1, false⟩,
   ⟨4077, 4085, 1024, 45, 13, 1, false⟩, ⟨4085, 4093, 1024, 45, 14, 1, false⟩,
   ⟨4093, 4101, 1024, 45, 14, 1, false⟩, ⟨4101, 4109, 1024, 44, 14, 1, false⟩,
   ⟨4109, 4117, 1024, 44, 14, 1, false⟩, ⟨4117, 4125, 1024, 44, 15, 1, false⟩,
   ⟨4125, 4133, 1024, 44, 15, 1, false⟩, ⟨4133, 4141, 1024, 44, 15, 1, false⟩,
   ⟨4141, 4149, 1024, 44, 15, 1, false⟩, ⟨4149, 4157, 1024, 44, 15, 1, false⟩,
   ⟨4157, 4165, 1024, 44, 15, 1, false⟩, ⟨4165, 4173, 1024, 44, 15, 1, false⟩,
   ⟨4173, 4181, 1024, 44, 15, 1, false⟩, ⟨4181, 4189, 1024, 44, 15, 1, false⟩,
   ⟨4189, 4197, 1024, 44, 15, 1, false⟩, ⟨4197, 4205, 1024, 44, 15, 1, false⟩,
   ⟨4205, 4213, 1024, 44, 15, 1, false⟩, ⟨4213, 4221, 1024, 44, 15, 1, false⟩,
   ⟨4221, 4229, 1024, 44, 15, 1, false⟩, ⟨4229, 4237, 1024, 44, 15, 1, false⟩,
   ⟨4237, 4245, 1024, 44, 15, 1, false⟩, ⟨4245, 4253, 1024, 44, 15, 1, false⟩,
   ⟨4253, 4261, 1024, 44, 14, 1, false⟩, ⟨4261, 4269, 1024, 44, 14, 1, false⟩,
   ⟨4269, 4277, 1024, 44, 14, 1, false⟩, ⟨4277, 4285, 1024, 44, 14, 1, false⟩,
   ⟨4285, 4293, 1024, 44, 14, 1, false⟩, ⟨4293, 4301, 1024, 44, 14, 1, false⟩,
   ⟨4301, 4309, 1024, 44, 13, 1, false⟩, ⟨4309, 4317, 1024, 44, 13, 1, false⟩,
   ⟨4317, 4325, 1024, 44, 13, 1, false⟩, ⟨4325, 4333, 1024, 44, 13, 1, false⟩,
   ⟨4333, 4349, 1024, 44, 15, 1, false⟩, ⟨4349, 4365, 1024, 44, 15, 1, false⟩,
   ⟨4365, 4381, 1024, 44, 15, 1, false⟩, ⟨4381, 4397, 1024, 44, 14, 1, false⟩,
   ⟨4397, 4413, 1024, 44, 14, 1, false⟩, ⟨4413, 4429, 1024, 44, 14, 1, false⟩,
   ⟨4429, 4445, 1024, 44, 13, 1, false⟩, ⟨4445, 4461, 1024, 44, 13, 1, false⟩,
   ⟨4461, 4477, 1024, 44, 13, 1, false⟩, ⟨4477, 4493, 1024, 44, 13, 1, false⟩,
   ⟨4493, 4509, 1024, 44, 13, 1, false⟩, ⟨4509, 4525, 1024, 44, 13, 1, false⟩,
   ⟨4525, 4541, 1024, 44, 13, 1, false⟩, ⟨4541, 4557, 1024, 44, 13, 1, false⟩,
   ⟨4557, 4573, 1024, 44, 13, 1, false⟩, ⟨4573, 4589, 1024, 44, 13, 1, false⟩,
   ⟨4589, 4605, 1024, 44, 13, 1, false⟩, ⟨4605, 4621, 1024, 44, 13, 1, false⟩,
   ⟨4621, 4637, 1024, 44, 13, 1, false⟩, ⟨4637, 4653, 1024, 44, 13, 1, false⟩,
   ⟨4653, 4669, 1024, 44, 13, 1, false⟩, ⟨4669, 4685, 1024, 44, 13, 1, false⟩]
private def m9t05l_00b_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4685, 4701, 1024, 44, 13, 1, false⟩, ⟨4701, 4717, 1024, 44, 13, 1, false⟩,
   ⟨4717, 4733, 1024, 44, 13, 1, false⟩, ⟨4733, 4749, 1024, 44, 13, 1, false⟩,
   ⟨4749, 4765, 1024, 44, 13, 1, false⟩, ⟨4765, 4781, 1024, 44, 13, 1, false⟩,
   ⟨4781, 4797, 1024, 44, 13, 1, false⟩, ⟨4797, 4813, 1024, 44, 13, 1, false⟩,
   ⟨4813, 4829, 1024, 44, 13, 1, false⟩, ⟨4829, 4845, 1024, 44, 13, 1, false⟩,
   ⟨4845, 4861, 1024, 44, 13, 1, false⟩, ⟨4861, 4877, 1024, 44, 13, 1, false⟩,
   ⟨4877, 4893, 1024, 44, 13, 1, false⟩, ⟨4893, 4909, 1024, 44, 13, 1, false⟩,
   ⟨4909, 4925, 1024, 44, 13, 1, false⟩, ⟨4925, 4941, 1024, 44, 13, 1, false⟩,
   ⟨4941, 4957, 1024, 44, 13, 1, false⟩, ⟨4957, 4973, 1024, 44, 13, 1, false⟩,
   ⟨4973, 4989, 1024, 44, 13, 1, false⟩, ⟨4989, 5005, 1024, 44, 13, 1, false⟩,
   ⟨5005, 5021, 1024, 44, 13, 1, false⟩, ⟨5021, 5037, 1024, 44, 13, 1, false⟩,
   ⟨5037, 5053, 1024, 44, 13, 1, false⟩, ⟨5053, 5069, 1024, 44, 13, 1, false⟩,
   ⟨5069, 5085, 1024, 44, 13, 1, false⟩, ⟨5085, 5101, 1024, 44, 13, 1, false⟩,
   ⟨5101, 5117, 1024, 44, 13, 1, false⟩, ⟨5117, 5133, 1024, 44, 13, 1, false⟩,
   ⟨5133, 5149, 1024, 43, 14, 1, false⟩, ⟨5149, 5165, 1024, 43, 14, 1, false⟩,
   ⟨5165, 5181, 1024, 43, 14, 1, false⟩, ⟨5181, 5197, 1024, 43, 14, 1, false⟩,
   ⟨5197, 5213, 1024, 43, 14, 1, false⟩, ⟨5213, 5229, 1024, 43, 14, 1, false⟩,
   ⟨5229, 5245, 1024, 43, 14, 1, false⟩, ⟨5245, 5261, 1024, 43, 15, 1, false⟩,
   ⟨5261, 5277, 1024, 43, 15, 1, false⟩, ⟨5277, 5293, 1024, 43, 15, 1, false⟩,
   ⟨5293, 5309, 1024, 43, 15, 1, false⟩, ⟨5309, 5325, 1024, 43, 15, 1, false⟩,
   ⟨5325, 5341, 1024, 43, 15, 1, false⟩, ⟨5341, 5357, 1024, 43, 15, 1, false⟩,
   ⟨5357, 5373, 1024, 43, 15, 1, false⟩, ⟨5373, 5389, 1024, 43, 15, 1, false⟩,
   ⟨5389, 5405, 1024, 43, 15, 1, false⟩, ⟨5405, 5421, 1024, 43, 15, 1, false⟩,
   ⟨5421, 5437, 1024, 43, 15, 1, false⟩, ⟨5437, 5453, 1024, 43, 15, 1, false⟩,
   ⟨5453, 5469, 1024, 43, 15, 1, false⟩, ⟨5469, 5485, 1024, 43, 15, 1, false⟩,
   ⟨5485, 5501, 1024, 43, 15, 1, false⟩, ⟨5501, 5517, 1024, 43, 15, 1, false⟩,
   ⟨5517, 5533, 1024, 43, 15, 1, false⟩, ⟨5533, 5549, 1024, 43, 15, 1, false⟩,
   ⟨5549, 5565, 1024, 43, 15, 1, false⟩, ⟨5565, 5581, 1024, 43, 14, 1, false⟩,
   ⟨5581, 5597, 1024, 43, 14, 1, false⟩, ⟨5597, 5613, 1024, 43, 14, 1, false⟩,
   ⟨5613, 5629, 1024, 43, 14, 1, false⟩, ⟨5629, 5645, 1024, 43, 14, 1, false⟩]
private def m9t05l_00b_od2_g0_boxes_c2 : List OddFastBox :=
  [⟨5645, 5661, 1024, 43, 14, 1, false⟩, ⟨5661, 5677, 1024, 43, 13, 1, false⟩,
   ⟨5677, 5693, 1024, 43, 13, 1, false⟩, ⟨5693, 5709, 1024, 43, 13, 1, false⟩,
   ⟨5709, 5725, 1024, 43, 13, 1, false⟩, ⟨5725, 5741, 1024, 43, 13, 1, false⟩,
   ⟨5741, 5757, 1024, 43, 13, 1, false⟩, ⟨5757, 5773, 1024, 43, 13, 1, false⟩,
   ⟨5773, 5789, 1024, 43, 13, 1, false⟩, ⟨5789, 5805, 1024, 43, 13, 1, false⟩,
   ⟨5805, 5821, 1024, 43, 13, 1, false⟩, ⟨5821, 5837, 1024, 43, 13, 1, false⟩,
   ⟨5837, 5853, 1024, 43, 13, 1, false⟩, ⟨5853, 5869, 1024, 43, 13, 1, false⟩,
   ⟨5869, 5885, 1024, 43, 13, 1, false⟩, ⟨5885, 5897, 1024, 43, 12, 1, false⟩,
   ⟨5897, 5909, 1024, 43, 12, 1, false⟩]
private def m9t05l_00b_od2_g0_boxes : List OddFastBox :=
  m9t05l_00b_od2_g0_boxes_c0 ++ m9t05l_00b_od2_g0_boxes_c1 ++ m9t05l_00b_od2_g0_boxes_c2
private theorem m9t05l_00b_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 2 48 1 5909 1024
      4685 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 2 48 1 5909 1024
      4005 1024 (m9t05l_00b_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_59 <|
  hr
private theorem m9t05l_00b_od2_g0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 2 48 1 5909 1024
      5645 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 2 48 1 5909 1024
      4685 1024 (m9t05l_00b_od2_g0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_116 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_117 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_118 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_119 <|
  hr
private theorem m9t05l_00b_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 2 48 1 5909 1024
      5645 1024 m9t05l_00b_od2_g0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_120 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_121 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_122 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_123 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_124 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_125 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_126 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_127 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_128 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_129 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_130 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_131 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_132 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_133 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_134 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_135 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od2_g0_136 <|
  checkOddSegFast_nil (by decide)
private theorem m9t05l_00b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 2 48 1 5909 1024
      4005 1024 m9t05l_00b_od2_g0_boxes = true :=
  m9t05l_00b_od2_g0_ok_s0 <|
  m9t05l_00b_od2_g0_ok_s1 <|
  m9t05l_00b_od2_g0_ok_last

private theorem m9t05l_00b_od2_g0 :
    OnRect 2067 2068 5569 5570 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t05l_00b_alpha 48 1 2
        4005 1024 5909 1024) :=
  m9t05l_00b_gOddSeg 2 4005 1024 (by decide) 5909 1024 (by decide)
    m9t05l_00b_od2_g0_boxes rfl m9t05l_00b_od2_g0_ok

private theorem m9t05l_00b_od3_g0_0 :
    m9t05l_00b_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private def m9t05l_00b_od3_g0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 15, 4, true⟩]
private theorem m9t05l_00b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 3 48 1 257 64 256 64 m9t05l_00b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9t05l_00b_od3_g0 :
    OnRect 2067 2068 5569 5570 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t05l_00b_alpha 48 1 3
        256 64 257 64) :=
  m9t05l_00b_gOddSeg 3 256 64 (by decide) 257 64 (by decide)
    m9t05l_00b_od3_g0_boxes rfl m9t05l_00b_od3_g0_ok

private theorem m9t05l_00b_od3_g1_0 :
    m9t05l_00b_odBoxOk 3
      ⟨4614, 4623, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_1 :
    m9t05l_00b_odBoxOk 3
      ⟨4623, 4632, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_2 :
    m9t05l_00b_odBoxOk 3
      ⟨4632, 4641, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_3 :
    m9t05l_00b_odBoxOk 3
      ⟨4641, 4650, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_4 :
    m9t05l_00b_odBoxOk 3
      ⟨4650, 4659, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_5 :
    m9t05l_00b_odBoxOk 3
      ⟨4659, 4668, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_6 :
    m9t05l_00b_odBoxOk 3
      ⟨4668, 4677, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_7 :
    m9t05l_00b_odBoxOk 3
      ⟨9354, 9363, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_8 :
    m9t05l_00b_odBoxOk 3
      ⟨9363, 9372, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_9 :
    m9t05l_00b_odBoxOk 3
      ⟨9372, 9381, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_10 :
    m9t05l_00b_odBoxOk 3
      ⟨9381, 9390, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_11 :
    m9t05l_00b_odBoxOk 3
      ⟨9390, 9399, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_12 :
    m9t05l_00b_odBoxOk 3
      ⟨9399, 9408, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_13 :
    m9t05l_00b_odBoxOk 3
      ⟨9408, 9417, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_14 :
    m9t05l_00b_odBoxOk 3
      ⟨9417, 9426, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_15 :
    m9t05l_00b_odBoxOk 3
      ⟨9426, 9435, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_16 :
    m9t05l_00b_odBoxOk 3
      ⟨9435, 9444, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_17 :
    m9t05l_00b_odBoxOk 3
      ⟨18888, 18897, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_18 :
    m9t05l_00b_odBoxOk 3
      ⟨18897, 18906, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_19 :
    m9t05l_00b_odBoxOk 3
      ⟨18906, 18915, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_20 :
    m9t05l_00b_odBoxOk 3
      ⟨18915, 18924, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_21 :
    m9t05l_00b_odBoxOk 3
      ⟨18924, 18933, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_22 :
    m9t05l_00b_odBoxOk 3
      ⟨18933, 18942, 4096, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_23 :
    m9t05l_00b_odBoxOk 3
      ⟨37884, 37893, 8192, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_24 :
    m9t05l_00b_odBoxOk 3
      ⟨37893, 37902, 8192, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_25 :
    m9t05l_00b_odBoxOk 3
      ⟨37902, 37911, 8192, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_26 :
    m9t05l_00b_odBoxOk 3
      ⟨37911, 37920, 8192, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_27 :
    m9t05l_00b_odBoxOk 3
      ⟨37920, 37929, 8192, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_28 :
    m9t05l_00b_odBoxOk 3
      ⟨37929, 37938, 8192, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_29 :
    m9t05l_00b_odBoxOk 3
      ⟨37938, 37947, 8192, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_30 :
    m9t05l_00b_odBoxOk 3
      ⟨37947, 37956, 8192, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_31 :
    m9t05l_00b_odBoxOk 3
      ⟨37956, 37965, 8192, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_32 :
    m9t05l_00b_odBoxOk 3
      ⟨37965, 37974, 8192, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_33 :
    m9t05l_00b_odBoxOk 3
      ⟨37974, 37983, 8192, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_34 :
    m9t05l_00b_odBoxOk 3
      ⟨37983, 38001, 8192, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_35 :
    m9t05l_00b_odBoxOk 3
      ⟨38001, 38019, 8192, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_36 :
    m9t05l_00b_odBoxOk 3
      ⟨38019, 38037, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_37 :
    m9t05l_00b_odBoxOk 3
      ⟨38037, 38055, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_38 :
    m9t05l_00b_odBoxOk 3
      ⟨38055, 38073, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_39 :
    m9t05l_00b_odBoxOk 3
      ⟨38073, 38091, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_40 :
    m9t05l_00b_odBoxOk 3
      ⟨38091, 38127, 8192, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_41 :
    m9t05l_00b_odBoxOk 3
      ⟨38127, 38163, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_42 :
    m9t05l_00b_odBoxOk 3
      ⟨38163, 38199, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_43 :
    m9t05l_00b_odBoxOk 3
      ⟨38199, 38235, 8192, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_44 :
    m9t05l_00b_odBoxOk 3
      ⟨38235, 38271, 8192, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_45 :
    m9t05l_00b_odBoxOk 3
      ⟨38271, 38307, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_46 :
    m9t05l_00b_odBoxOk 3
      ⟨38307, 38343, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_47 :
    m9t05l_00b_odBoxOk 3
      ⟨38343, 38379, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_48 :
    m9t05l_00b_odBoxOk 3
      ⟨38379, 38451, 8192, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_49 :
    m9t05l_00b_odBoxOk 3
      ⟨38451, 38523, 8192, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_50 :
    m9t05l_00b_odBoxOk 3
      ⟨38523, 38595, 8192, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_51 :
    m9t05l_00b_odBoxOk 3
      ⟨38595, 38667, 8192, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_52 :
    m9t05l_00b_odBoxOk 3
      ⟨38667, 38739, 8192, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_53 :
    m9t05l_00b_odBoxOk 3
      ⟨38739, 38811, 8192, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_54 :
    m9t05l_00b_odBoxOk 3
      ⟨38811, 38883, 8192, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_55 :
    m9t05l_00b_odBoxOk 3
      ⟨38883, 38955, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_56 :
    m9t05l_00b_odBoxOk 3
      ⟨38955, 39027, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_57 :
    m9t05l_00b_odBoxOk 3
      ⟨39027, 39099, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od3_g1_58 :
    m9t05l_00b_odBoxOk 3
      ⟨39099, 39216, 8192, 44, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t05l_00b_od3_g1_boxes : List OddFastBox :=
  [⟨4614, 4623, 1024, 44, 14, 1, false⟩, ⟨4623, 4632, 1024, 44, 14, 1, false⟩,
   ⟨4632, 4641, 1024, 44, 14, 1, false⟩, ⟨4641, 4650, 1024, 44, 14, 1, false⟩,
   ⟨4650, 4659, 1024, 44, 14, 1, false⟩, ⟨4659, 4668, 1024, 44, 15, 1, false⟩,
   ⟨4668, 4677, 1024, 44, 16, 1, false⟩, ⟨9354, 9363, 2048, 50, 14, 1, false⟩,
   ⟨9363, 9372, 2048, 50, 14, 1, false⟩, ⟨9372, 9381, 2048, 50, 14, 1, false⟩,
   ⟨9381, 9390, 2048, 50, 14, 1, false⟩, ⟨9390, 9399, 2048, 50, 14, 1, false⟩,
   ⟨9399, 9408, 2048, 50, 15, 1, false⟩, ⟨9408, 9417, 2048, 50, 15, 1, false⟩,
   ⟨9417, 9426, 2048, 50, 16, 1, false⟩, ⟨9426, 9435, 2048, 50, 16, 1, false⟩,
   ⟨9435, 9444, 2048, 50, 18, 1, false⟩, ⟨18888, 18897, 4096, 50, 16, 1, false⟩,
   ⟨18897, 18906, 4096, 50, 16, 1, false⟩, ⟨18906, 18915, 4096, 50, 16, 1, false⟩,
   ⟨18915, 18924, 4096, 50, 16, 1, false⟩, ⟨18924, 18933, 4096, 50, 17, 1, false⟩,
   ⟨18933, 18942, 4096, 50, 19, 1, false⟩, ⟨37884, 37893, 8192, 50, 17, 1, false⟩,
   ⟨37893, 37902, 8192, 50, 18, 1, false⟩, ⟨37902, 37911, 8192, 50, 18, 1, false⟩,
   ⟨37911, 37920, 8192, 50, 18, 1, false⟩, ⟨37920, 37929, 8192, 50, 18, 1, false⟩,
   ⟨37929, 37938, 8192, 50, 18, 1, false⟩, ⟨37938, 37947, 8192, 50, 18, 1, false⟩,
   ⟨37947, 37956, 8192, 50, 18, 1, false⟩, ⟨37956, 37965, 8192, 50, 18, 1, false⟩,
   ⟨37965, 37974, 8192, 50, 18, 1, false⟩, ⟨37974, 37983, 8192, 50, 17, 1, false⟩,
   ⟨37983, 38001, 8192, 50, 18, 1, false⟩, ⟨38001, 38019, 8192, 50, 17, 1, false⟩,
   ⟨38019, 38037, 8192, 50, 16, 1, false⟩, ⟨38037, 38055, 8192, 50, 16, 1, false⟩,
   ⟨38055, 38073, 8192, 50, 16, 1, false⟩, ⟨38073, 38091, 8192, 50, 16, 1, false⟩,
   ⟨38091, 38127, 8192, 50, 17, 1, false⟩, ⟨38127, 38163, 8192, 50, 16, 1, false⟩,
   ⟨38163, 38199, 8192, 50, 16, 1, false⟩, ⟨38199, 38235, 8192, 50, 15, 1, false⟩,
   ⟨38235, 38271, 8192, 50, 15, 1, false⟩, ⟨38271, 38307, 8192, 50, 14, 1, false⟩,
   ⟨38307, 38343, 8192, 50, 14, 1, false⟩, ⟨38343, 38379, 8192, 50, 14, 1, false⟩,
   ⟨38379, 38451, 8192, 44, 16, 1, false⟩, ⟨38451, 38523, 8192, 44, 15, 1, false⟩,
   ⟨38523, 38595, 8192, 44, 14, 1, false⟩, ⟨38595, 38667, 8192, 44, 14, 1, false⟩,
   ⟨38667, 38739, 8192, 44, 14, 1, false⟩, ⟨38739, 38811, 8192, 44, 14, 1, false⟩,
   ⟨38811, 38883, 8192, 44, 14, 1, false⟩, ⟨38883, 38955, 8192, 44, 13, 1, false⟩,
   ⟨38955, 39027, 8192, 44, 13, 1, false⟩, ⟨39027, 39099, 8192, 44, 13, 1, false⟩,
   ⟨39099, 39216, 8192, 44, 14, 1, false⟩]
private theorem m9t05l_00b_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 3 48 1 39216 8192 4614 1024 m9t05l_00b_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od3_g1_58 <|
  checkOddSegFast_nil (by decide)

private theorem m9t05l_00b_od3_g1 :
    OnRect 2067 2068 5569 5570 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t05l_00b_alpha 48 1 3
        4614 1024 39216 8192) :=
  m9t05l_00b_gOddSeg 3 4614 1024 (by decide) 39216 8192 (by decide)
    m9t05l_00b_od3_g1_boxes rfl m9t05l_00b_od3_g1_ok

private theorem m9t05l_00b_od4_g0_0 :
    m9t05l_00b_odBoxOk 4
      ⟨3117, 3122, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od4_g0_1 :
    m9t05l_00b_odBoxOk 4
      ⟨3122, 3127, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od4_g0_2 :
    m9t05l_00b_odBoxOk 4
      ⟨3127, 3132, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od4_g0_3 :
    m9t05l_00b_odBoxOk 4
      ⟨3132, 3137, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od4_g0_4 :
    m9t05l_00b_odBoxOk 4
      ⟨3137, 3142, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od4_g0_5 :
    m9t05l_00b_odBoxOk 4
      ⟨3142, 3147, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od4_g0_6 :
    m9t05l_00b_odBoxOk 4
      ⟨3147, 3157, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t05l_00b_od4_g0_boxes : List OddFastBox :=
  [⟨3117, 3122, 512, 42, 13, 1, false⟩, ⟨3122, 3127, 512, 42, 13, 1, false⟩,
   ⟨3127, 3132, 512, 42, 13, 1, false⟩, ⟨3132, 3137, 512, 42, 13, 1, false⟩,
   ⟨3137, 3142, 512, 42, 13, 1, false⟩, ⟨3142, 3147, 512, 42, 13, 1, false⟩,
   ⟨3147, 3157, 512, 42, 14, 1, false⟩]
private theorem m9t05l_00b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 4 48 1 3157 512 3117 512 m9t05l_00b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od4_g0_6 <|
  checkOddSegFast_nil (by decide)

private theorem m9t05l_00b_od4_g0 :
    OnRect 2067 2068 5569 5570 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t05l_00b_alpha 48 1 4
        3117 512 3157 512) :=
  m9t05l_00b_gOddSeg 4 3117 512 (by decide) 3157 512 (by decide)
    m9t05l_00b_od4_g0_boxes rfl m9t05l_00b_od4_g0_ok

private theorem m9t05l_00b_od5_g0_0 :
    m9t05l_00b_odBoxOk 5
      ⟨6623, 6638, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_1 :
    m9t05l_00b_odBoxOk 5
      ⟨13276, 13291, 2048, 48, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_2 :
    m9t05l_00b_odBoxOk 5
      ⟨13291, 13306, 2048, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_3 :
    m9t05l_00b_odBoxOk 5
      ⟨13306, 13321, 2048, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_4 :
    m9t05l_00b_odBoxOk 5
      ⟨13321, 13336, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_5 :
    m9t05l_00b_odBoxOk 5
      ⟨13336, 13351, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_6 :
    m9t05l_00b_odBoxOk 5
      ⟨13351, 13366, 2048, 48, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_7 :
    m9t05l_00b_odBoxOk 5
      ⟨26732, 26747, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_8 :
    m9t05l_00b_odBoxOk 5
      ⟨26747, 26762, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_9 :
    m9t05l_00b_odBoxOk 5
      ⟨13381, 13396, 2048, 48, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_10 :
    m9t05l_00b_odBoxOk 5
      ⟨13396, 13411, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_11 :
    m9t05l_00b_odBoxOk 5
      ⟨13411, 13426, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_12 :
    m9t05l_00b_odBoxOk 5
      ⟨13426, 13441, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_13 :
    m9t05l_00b_odBoxOk 5
      ⟨13441, 13456, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_14 :
    m9t05l_00b_odBoxOk 5
      ⟨13456, 13471, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_15 :
    m9t05l_00b_odBoxOk 5
      ⟨13471, 13486, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_16 :
    m9t05l_00b_odBoxOk 5
      ⟨13486, 13501, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_17 :
    m9t05l_00b_odBoxOk 5
      ⟨13501, 13516, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_18 :
    m9t05l_00b_odBoxOk 5
      ⟨13516, 13531, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_19 :
    m9t05l_00b_odBoxOk 5
      ⟨13531, 13546, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_20 :
    m9t05l_00b_odBoxOk 5
      ⟨13546, 13561, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_21 :
    m9t05l_00b_odBoxOk 5
      ⟨13561, 13576, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_22 :
    m9t05l_00b_odBoxOk 5
      ⟨13576, 13591, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_23 :
    m9t05l_00b_odBoxOk 5
      ⟨13591, 13606, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_24 :
    m9t05l_00b_odBoxOk 5
      ⟨13606, 13621, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_25 :
    m9t05l_00b_odBoxOk 5
      ⟨13621, 13636, 2048, 48, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_26 :
    m9t05l_00b_odBoxOk 5
      ⟨6818, 6833, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_27 :
    m9t05l_00b_odBoxOk 5
      ⟨6833, 6848, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g0_28 :
    m9t05l_00b_odBoxOk 5
      ⟨6848, 6863, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t05l_00b_od5_g0_boxes : List OddFastBox :=
  [⟨6623, 6638, 1024, 42, 14, 1, true⟩, ⟨13276, 13291, 2048, 48, 13, 1, true⟩,
   ⟨13291, 13306, 2048, 48, 14, 1, true⟩, ⟨13306, 13321, 2048, 48, 14, 1, true⟩,
   ⟨13321, 13336, 2048, 48, 15, 1, false⟩, ⟨13336, 13351, 2048, 48, 16, 1, false⟩,
   ⟨13351, 13366, 2048, 48, 18, 1, false⟩, ⟨26732, 26747, 4096, 48, 14, 1, false⟩,
   ⟨26747, 26762, 4096, 48, 14, 1, false⟩, ⟨13381, 13396, 2048, 48, 18, 1, false⟩,
   ⟨13396, 13411, 2048, 48, 16, 1, false⟩, ⟨13411, 13426, 2048, 48, 16, 1, false⟩,
   ⟨13426, 13441, 2048, 48, 15, 1, false⟩, ⟨13441, 13456, 2048, 48, 14, 1, false⟩,
   ⟨13456, 13471, 2048, 48, 14, 1, false⟩, ⟨13471, 13486, 2048, 48, 14, 1, false⟩,
   ⟨13486, 13501, 2048, 48, 14, 1, false⟩, ⟨13501, 13516, 2048, 48, 14, 1, false⟩,
   ⟨13516, 13531, 2048, 48, 14, 1, false⟩, ⟨13531, 13546, 2048, 48, 13, 1, false⟩,
   ⟨13546, 13561, 2048, 48, 13, 1, false⟩, ⟨13561, 13576, 2048, 48, 13, 1, false⟩,
   ⟨13576, 13591, 2048, 48, 13, 1, false⟩, ⟨13591, 13606, 2048, 48, 13, 1, false⟩,
   ⟨13606, 13621, 2048, 48, 13, 1, false⟩, ⟨13621, 13636, 2048, 48, 12, 1, false⟩,
   ⟨6818, 6833, 1024, 42, 16, 1, false⟩, ⟨6833, 6848, 1024, 42, 14, 1, false⟩,
   ⟨6848, 6863, 1024, 42, 14, 1, false⟩]
private theorem m9t05l_00b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 5 48 1 6863 1024 6623 1024 m9t05l_00b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g0_28 <|
  checkOddSegFast_nil (by decide)

private theorem m9t05l_00b_od5_g0 :
    OnRect 2067 2068 5569 5570 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t05l_00b_alpha 48 1 5
        6623 1024 6863 1024) :=
  m9t05l_00b_gOddSeg 5 6623 1024 (by decide) 6863 1024 (by decide)
    m9t05l_00b_od5_g0_boxes rfl m9t05l_00b_od5_g0_ok

private theorem m9t05l_00b_od5_g1_0 :
    m9t05l_00b_odBoxOk 5
      ⟨13870, 13887, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_1 :
    m9t05l_00b_odBoxOk 5
      ⟨13887, 13904, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_2 :
    m9t05l_00b_odBoxOk 5
      ⟨13904, 13921, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_3 :
    m9t05l_00b_odBoxOk 5
      ⟨13921, 13938, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_4 :
    m9t05l_00b_odBoxOk 5
      ⟨13938, 13955, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_5 :
    m9t05l_00b_odBoxOk 5
      ⟨13955, 13972, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_6 :
    m9t05l_00b_odBoxOk 5
      ⟨13972, 13989, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_7 :
    m9t05l_00b_odBoxOk 5
      ⟨13989, 14006, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_8 :
    m9t05l_00b_odBoxOk 5
      ⟨14006, 14023, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_9 :
    m9t05l_00b_odBoxOk 5
      ⟨14023, 14040, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_10 :
    m9t05l_00b_odBoxOk 5
      ⟨14040, 14057, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_11 :
    m9t05l_00b_odBoxOk 5
      ⟨14057, 14074, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_12 :
    m9t05l_00b_odBoxOk 5
      ⟨14074, 14091, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_13 :
    m9t05l_00b_odBoxOk 5
      ⟨14091, 14108, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_14 :
    m9t05l_00b_odBoxOk 5
      ⟨14108, 14125, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_15 :
    m9t05l_00b_odBoxOk 5
      ⟨14125, 14142, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_16 :
    m9t05l_00b_odBoxOk 5
      ⟨14142, 14159, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_17 :
    m9t05l_00b_odBoxOk 5
      ⟨14159, 14176, 2048, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_18 :
    m9t05l_00b_odBoxOk 5
      ⟨14176, 14193, 2048, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_19 :
    m9t05l_00b_odBoxOk 5
      ⟨14193, 14210, 2048, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_20 :
    m9t05l_00b_odBoxOk 5
      ⟨14210, 14227, 2048, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_21 :
    m9t05l_00b_odBoxOk 5
      ⟨14227, 14244, 2048, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_22 :
    m9t05l_00b_odBoxOk 5
      ⟨14244, 14261, 2048, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_23 :
    m9t05l_00b_odBoxOk 5
      ⟨14261, 14278, 2048, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_24 :
    m9t05l_00b_odBoxOk 5
      ⟨14278, 14295, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_25 :
    m9t05l_00b_odBoxOk 5
      ⟨14295, 14312, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_26 :
    m9t05l_00b_odBoxOk 5
      ⟨14312, 14329, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_27 :
    m9t05l_00b_odBoxOk 5
      ⟨14329, 14346, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_28 :
    m9t05l_00b_odBoxOk 5
      ⟨14346, 14363, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_29 :
    m9t05l_00b_odBoxOk 5
      ⟨14363, 14380, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_30 :
    m9t05l_00b_odBoxOk 5
      ⟨14380, 14397, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_g1_31 :
    m9t05l_00b_odBoxOk 5
      ⟨14397, 14414, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t05l_00b_od5_g1_boxes : List OddFastBox :=
  [⟨13870, 13887, 2048, 42, 12, 1, false⟩, ⟨13887, 13904, 2048, 42, 12, 1, false⟩,
   ⟨13904, 13921, 2048, 42, 12, 1, false⟩, ⟨13921, 13938, 2048, 42, 12, 1, false⟩,
   ⟨13938, 13955, 2048, 42, 12, 1, false⟩, ⟨13955, 13972, 2048, 42, 12, 1, false⟩,
   ⟨13972, 13989, 2048, 42, 13, 1, false⟩, ⟨13989, 14006, 2048, 42, 13, 1, false⟩,
   ⟨14006, 14023, 2048, 42, 13, 1, false⟩, ⟨14023, 14040, 2048, 42, 13, 1, false⟩,
   ⟨14040, 14057, 2048, 42, 13, 1, false⟩, ⟨14057, 14074, 2048, 42, 13, 1, false⟩,
   ⟨14074, 14091, 2048, 42, 14, 1, false⟩, ⟨14091, 14108, 2048, 42, 14, 1, false⟩,
   ⟨14108, 14125, 2048, 42, 14, 1, false⟩, ⟨14125, 14142, 2048, 42, 14, 1, false⟩,
   ⟨14142, 14159, 2048, 42, 14, 1, false⟩, ⟨14159, 14176, 2048, 42, 15, 1, false⟩,
   ⟨14176, 14193, 2048, 42, 15, 1, false⟩, ⟨14193, 14210, 2048, 42, 16, 1, false⟩,
   ⟨14210, 14227, 2048, 42, 16, 1, false⟩, ⟨14227, 14244, 2048, 42, 16, 1, false⟩,
   ⟨14244, 14261, 2048, 42, 16, 1, false⟩, ⟨14261, 14278, 2048, 42, 15, 1, false⟩,
   ⟨14278, 14295, 2048, 42, 14, 1, false⟩, ⟨14295, 14312, 2048, 42, 14, 1, false⟩,
   ⟨14312, 14329, 2048, 42, 14, 1, false⟩, ⟨14329, 14346, 2048, 42, 14, 1, false⟩,
   ⟨14346, 14363, 2048, 41, 13, 1, false⟩, ⟨14363, 14380, 2048, 41, 13, 1, false⟩,
   ⟨14380, 14397, 2048, 41, 12, 1, false⟩, ⟨14397, 14414, 2048, 41, 12, 1, false⟩]
private theorem m9t05l_00b_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 5 48 1 14414 2048 13870 2048 m9t05l_00b_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od5_g1_31 <|
  checkOddSegFast_nil (by decide)

private theorem m9t05l_00b_od5_g1 :
    OnRect 2067 2068 5569 5570 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t05l_00b_alpha 48 1 5
        13870 2048 14414 2048) :=
  m9t05l_00b_gOddSeg 5 13870 2048 (by decide) 14414 2048 (by decide)
    m9t05l_00b_od5_g1_boxes rfl m9t05l_00b_od5_g1_ok

private theorem m9t05l_00b_od6_g0_0 :
    m9t05l_00b_odBoxOk 6
      ⟨8089, 8095, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od6_g0_1 :
    m9t05l_00b_odBoxOk 6
      ⟨8095, 8101, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od6_g0_2 :
    m9t05l_00b_odBoxOk 6
      ⟨8101, 8104, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od6_g0_3 :
    m9t05l_00b_odBoxOk 6
      ⟨8104, 8107, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od6_g0_4 :
    m9t05l_00b_odBoxOk 6
      ⟨8107, 8110, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od6_g0_5 :
    m9t05l_00b_odBoxOk 6
      ⟨8110, 8113, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od6_g0_6 :
    m9t05l_00b_odBoxOk 6
      ⟨8113, 8119, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od6_g0_7 :
    m9t05l_00b_odBoxOk 6
      ⟨8119, 8125, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od6_g0_8 :
    m9t05l_00b_odBoxOk 6
      ⟨8125, 8137, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t05l_00b_od6_g0_boxes : List OddFastBox :=
  [⟨8089, 8095, 1024, 47, 13, 1, false⟩, ⟨8095, 8101, 1024, 47, 14, 1, false⟩,
   ⟨8101, 8104, 1024, 47, 13, 1, false⟩, ⟨8104, 8107, 1024, 47, 15, 1, false⟩,
   ⟨8107, 8110, 1024, 47, 15, 1, false⟩, ⟨8110, 8113, 1024, 47, 15, 1, false⟩,
   ⟨8113, 8119, 1024, 47, 15, 1, false⟩, ⟨8119, 8125, 1024, 47, 13, 1, false⟩,
   ⟨8125, 8137, 1024, 41, 13, 1, false⟩]
private theorem m9t05l_00b_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 6 48 1 8137 1024 8089 1024 m9t05l_00b_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od6_g0_8 <|
  checkOddSegFast_nil (by decide)

private theorem m9t05l_00b_od6_g0 :
    OnRect 2067 2068 5569 5570 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t05l_00b_alpha 48 1 6
        8089 1024 8137 1024) :=
  m9t05l_00b_gOddSeg 6 8089 1024 (by decide) 8137 1024 (by decide)
    m9t05l_00b_od6_g0_boxes rfl m9t05l_00b_od6_g0_ok

private theorem m9t05l_00b_od7_g0_0 :
    m9t05l_00b_odBoxOk 7
      ⟨9029, 9045, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od7_g0_1 :
    m9t05l_00b_odBoxOk 7
      ⟨9045, 9061, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t05l_00b_od7_g0_boxes : List OddFastBox :=
  [⟨9029, 9045, 1024, 40, 12, 1, false⟩, ⟨9045, 9061, 1024, 40, 12, 1, false⟩]
private theorem m9t05l_00b_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 7 48 1 9061 1024 9029 1024 m9t05l_00b_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od7_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t05l_00b_od7_g0 :
    OnRect 2067 2068 5569 5570 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t05l_00b_alpha 48 1 7
        9029 1024 9061 1024) :=
  m9t05l_00b_gOddSeg 7 9029 1024 (by decide) 9061 1024 (by decide)
    m9t05l_00b_od7_g0_boxes rfl m9t05l_00b_od7_g0_ok

private theorem m9t05l_00b_od8_g0_0 :
    m9t05l_00b_odBoxOk 8
      ⟨10369, 10377, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_g0_1 :
    m9t05l_00b_odBoxOk 8
      ⟨10377, 10385, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_g0_2 :
    m9t05l_00b_odBoxOk 8
      ⟨10385, 10393, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_g0_3 :
    m9t05l_00b_odBoxOk 8
      ⟨10393, 10401, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private def m9t05l_00b_od8_g0_boxes : List OddFastBox :=
  [⟨10369, 10377, 1024, 38, 11, 1, false⟩, ⟨10377, 10385, 1024, 38, 11, 1, false⟩,
   ⟨10385, 10393, 1024, 38, 11, 1, false⟩, ⟨10393, 10401, 1024, 38, 11, 1, false⟩]
private theorem m9t05l_00b_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 8 48 1 10401 1024 10369 1024 m9t05l_00b_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t05l_00b_od8_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9t05l_00b_od8_g0 :
    OnRect 2067 2068 5569 5570 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t05l_00b_alpha 48 1 8
        10369 1024 10401 1024) :=
  m9t05l_00b_gOddSeg 8 10369 1024 (by decide) 10401 1024 (by decide)
    m9t05l_00b_od8_g0_boxes rfl m9t05l_00b_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
