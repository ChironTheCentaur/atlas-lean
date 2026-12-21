/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B28bCore

/-!
# Tile-level gap boxes for `m8b_28b` (windows the parent `pcp044` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m8b_28b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m8b_28b_m11 m8b_28b_m12 m8b_28b_m22
      m8b_28b_m11Col m8b_28b_m12Col m8b_28b_m22Col
      m8b_28b_hsI m8b_28b_hσI m8b_28b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2685 2690 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_28b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_28b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m8b_28b_m11 m8b_28b_m12 m8b_28b_m22
    m8b_28b_m11Col m8b_28b_m12Col m8b_28b_m22Col
    (by decide) (by decide) (by decide) m8b_28b_mat_ok
    m8b_28b_m11Col_ok m8b_28b_m12Col_ok m8b_28b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m8b_28b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m8b_28b_pPos m8b_28b_pNeg
      m8b_28b_pPosCol m8b_28b_pNegCol
      1032 1034 2685 2690 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2685 2690 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_28b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m8b_28b_δ0I.Mem s35_scale
      (((2685 + 2690 - (1032 + 1034) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m8b_28b_hδI.Mem s35_scale
      (((2690 - 2685 + (1034 - 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_28b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_28b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m8b_28b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m8b_28b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_28b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m8b_28b_psi_ok
    m8b_28b_pPosCol_ok m8b_28b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m8b_28b_ev4_g0_0 :
    m8b_28b_evBoxOk 4
      ⟨5339, 5353, 1024, 22, 8, 2⟩ = true := by
  decide +kernel
private theorem m8b_28b_ev4_g0_1 :
    m8b_28b_evBoxOk 4
      ⟨5353, 5360, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_28b_ev4_g0_2 :
    m8b_28b_evBoxOk 4
      ⟨5360, 5367, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_28b_ev4_g0_3 :
    m8b_28b_evBoxOk 4
      ⟨5367, 5374, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_28b_ev4_g0_4 :
    m8b_28b_evBoxOk 4
      ⟨5374, 5381, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_28b_ev4_g0_5 :
    m8b_28b_evBoxOk 4
      ⟨5381, 5388, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_28b_ev4_g0_6 :
    m8b_28b_evBoxOk 4
      ⟨5388, 5395, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_28b_ev4_g0_7 :
    m8b_28b_evBoxOk 4
      ⟨5395, 5402, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_28b_ev4_g0_8 :
    m8b_28b_evBoxOk 4
      ⟨5402, 5409, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_28b_ev4_g0_9 :
    m8b_28b_evBoxOk 4
      ⟨5409, 5423, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8b_28b_ev4_g0_10 :
    m8b_28b_evBoxOk 4
      ⟨5423, 5437, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_28b_ev4_g0_11 :
    m8b_28b_evBoxOk 4
      ⟨5437, 5451, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private def m8b_28b_ev4_g0_boxes : List EvenFastBox :=
  [⟨5339, 5353, 1024, 22, 8, 2⟩, ⟨5353, 5360, 1024, 26, 7, 1⟩, ⟨5360, 5367, 1024, 26, 7, 1⟩,
   ⟨5367, 5374, 1024, 26, 7, 1⟩, ⟨5374, 5381, 1024, 26, 7, 1⟩, ⟨5381, 5388, 1024, 26, 7, 1⟩,
   ⟨5388, 5395, 1024, 26, 7, 1⟩, ⟨5395, 5402, 1024, 26, 6, 1⟩, ⟨5402, 5409, 1024, 26, 6, 1⟩,
   ⟨5409, 5423, 1024, 22, 8, 1⟩, ⟨5423, 5437, 1024, 22, 7, 1⟩, ⟨5437, 5451, 1024, 22, 7, 1⟩]
private theorem m8b_28b_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8b_28b_m11 m8b_28b_m12 m8b_28b_m22
      m8b_28b_m11Col m8b_28b_m12Col m8b_28b_m22Col
      m8b_28b_hsI m8b_28b_hσI m8b_28b_heI
      4 48 1 5451 1024 5339 1024 m8b_28b_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8b_28b_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_28b_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_28b_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_28b_ev4_g0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_28b_ev4_g0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_28b_ev4_g0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_28b_ev4_g0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_28b_ev4_g0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_28b_ev4_g0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_28b_ev4_g0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_28b_ev4_g0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_28b_ev4_g0_11 <|
  checkEvenSegFast_nil (by decide)

private theorem m8b_28b_ev4_g0 :
    OnRect 1032 1034 2685 2690 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_28b_alpha 48 1 4
        5339 1024 5451 1024) :=
  m8b_28b_gEvenSeg 4 5339 1024 (by decide) 5451 1024 (by decide)
    m8b_28b_ev4_g0_boxes rfl m8b_28b_ev4_g0_ok

private theorem m8b_28b_ev6_g0_0 :
    m8b_28b_evBoxOk 6
      ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_28b_ev6_g0_1 :
    m8b_28b_evBoxOk 6
      ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private def m8b_28b_ev6_g0_boxes : List EvenFastBox :=
  [⟨896, 897, 128, 21, 6, 1⟩, ⟨897, 898, 128, 21, 6, 1⟩]
private theorem m8b_28b_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8b_28b_m11 m8b_28b_m12 m8b_28b_m22
      m8b_28b_m11Col m8b_28b_m12Col m8b_28b_m22Col
      m8b_28b_hsI m8b_28b_hσI m8b_28b_heI
      6 48 1 898 128 896 128 m8b_28b_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8b_28b_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_28b_ev6_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m8b_28b_ev6_g0 :
    OnRect 1032 1034 2685 2690 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_28b_alpha 48 1 6
        896 128 898 128) :=
  m8b_28b_gEvenSeg 6 896 128 (by decide) 898 128 (by decide)
    m8b_28b_ev6_g0_boxes rfl m8b_28b_ev6_g0_ok

private theorem m8b_28b_od0_g0_0 :
    m8b_28b_odBoxOk 0
      ⟨48, 49, 16, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def m8b_28b_od0_g0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, false⟩]
private theorem m8b_28b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_28b_pPos m8b_28b_pNeg m8b_28b_pPosCol m8b_28b_pNegCol
      1032 1034 2685 2690 2000 0 48 1 49 16 48 16 m8b_28b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_28b_od0_g0 :
    OnRect 1032 1034 2685 2690 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_28b_alpha 48 1 0
        48 16 49 16) :=
  m8b_28b_gOddSeg 0 48 16 (by decide) 49 16 (by decide)
    m8b_28b_od0_g0_boxes rfl m8b_28b_od0_g0_ok

private theorem m8b_28b_od1_g0_0 :
    m8b_28b_odBoxOk 1
      ⟨128, 129, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private def m8b_28b_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 12, 1, true⟩]
private theorem m8b_28b_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_28b_pPos m8b_28b_pNeg m8b_28b_pPosCol m8b_28b_pNegCol
      1032 1034 2685 2690 2000 1 48 1 129 64 128 64 m8b_28b_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_28b_od1_g0 :
    OnRect 1032 1034 2685 2690 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_28b_alpha 48 1 1
        128 64 129 64) :=
  m8b_28b_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    m8b_28b_od1_g0_boxes rfl m8b_28b_od1_g0_ok

private theorem m8b_28b_od2_g0_0 :
    m8b_28b_odBoxOk 2
      ⟨3301, 3365, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_1 :
    m8b_28b_odBoxOk 2
      ⟨3365, 3429, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_2 :
    m8b_28b_odBoxOk 2
      ⟨3429, 3493, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_3 :
    m8b_28b_odBoxOk 2
      ⟨3493, 3525, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_4 :
    m8b_28b_odBoxOk 2
      ⟨3525, 3557, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_5 :
    m8b_28b_odBoxOk 2
      ⟨3557, 3589, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_6 :
    m8b_28b_odBoxOk 2
      ⟨3589, 3605, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_7 :
    m8b_28b_odBoxOk 2
      ⟨3605, 3621, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_8 :
    m8b_28b_odBoxOk 2
      ⟨3621, 3637, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_9 :
    m8b_28b_odBoxOk 2
      ⟨3637, 3653, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_10 :
    m8b_28b_odBoxOk 2
      ⟨3653, 3669, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_11 :
    m8b_28b_odBoxOk 2
      ⟨3669, 3685, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_12 :
    m8b_28b_odBoxOk 2
      ⟨3685, 3701, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_13 :
    m8b_28b_odBoxOk 2
      ⟨3701, 3717, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_14 :
    m8b_28b_odBoxOk 2
      ⟨3717, 3733, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_15 :
    m8b_28b_odBoxOk 2
      ⟨3733, 3749, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_16 :
    m8b_28b_odBoxOk 2
      ⟨3749, 3765, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_17 :
    m8b_28b_odBoxOk 2
      ⟨3765, 3781, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_18 :
    m8b_28b_odBoxOk 2
      ⟨3781, 3797, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_19 :
    m8b_28b_odBoxOk 2
      ⟨3797, 3813, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_20 :
    m8b_28b_odBoxOk 2
      ⟨3813, 3829, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_21 :
    m8b_28b_odBoxOk 2
      ⟨3829, 3845, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_22 :
    m8b_28b_odBoxOk 2
      ⟨3845, 3861, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_23 :
    m8b_28b_odBoxOk 2
      ⟨3861, 3877, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_24 :
    m8b_28b_odBoxOk 2
      ⟨3877, 3893, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_25 :
    m8b_28b_odBoxOk 2
      ⟨3893, 3909, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_26 :
    m8b_28b_odBoxOk 2
      ⟨3909, 3941, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_27 :
    m8b_28b_odBoxOk 2
      ⟨3941, 3973, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_28 :
    m8b_28b_odBoxOk 2
      ⟨3973, 4005, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_29 :
    m8b_28b_odBoxOk 2
      ⟨4005, 4037, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_30 :
    m8b_28b_odBoxOk 2
      ⟨4037, 4069, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_31 :
    m8b_28b_odBoxOk 2
      ⟨4069, 4101, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_32 :
    m8b_28b_odBoxOk 2
      ⟨4101, 4133, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_33 :
    m8b_28b_odBoxOk 2
      ⟨4133, 4165, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_34 :
    m8b_28b_odBoxOk 2
      ⟨4165, 4197, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_35 :
    m8b_28b_odBoxOk 2
      ⟨4197, 4229, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_36 :
    m8b_28b_odBoxOk 2
      ⟨4229, 4261, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_37 :
    m8b_28b_odBoxOk 2
      ⟨4261, 4293, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_38 :
    m8b_28b_odBoxOk 2
      ⟨4293, 4325, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_39 :
    m8b_28b_odBoxOk 2
      ⟨4325, 4357, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_40 :
    m8b_28b_odBoxOk 2
      ⟨4357, 4389, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_41 :
    m8b_28b_odBoxOk 2
      ⟨4389, 4421, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_42 :
    m8b_28b_odBoxOk 2
      ⟨4421, 4453, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_43 :
    m8b_28b_odBoxOk 2
      ⟨4453, 4485, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_44 :
    m8b_28b_odBoxOk 2
      ⟨4485, 4517, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_45 :
    m8b_28b_odBoxOk 2
      ⟨4517, 4549, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_46 :
    m8b_28b_odBoxOk 2
      ⟨4549, 4581, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_47 :
    m8b_28b_odBoxOk 2
      ⟨4581, 4613, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_48 :
    m8b_28b_odBoxOk 2
      ⟨4613, 4645, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_49 :
    m8b_28b_odBoxOk 2
      ⟨4645, 4677, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_50 :
    m8b_28b_odBoxOk 2
      ⟨4677, 4709, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_51 :
    m8b_28b_odBoxOk 2
      ⟨4709, 4741, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_52 :
    m8b_28b_odBoxOk 2
      ⟨4741, 4773, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_53 :
    m8b_28b_odBoxOk 2
      ⟨4773, 4805, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_54 :
    m8b_28b_odBoxOk 2
      ⟨4805, 4837, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_55 :
    m8b_28b_odBoxOk 2
      ⟨4837, 4869, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_56 :
    m8b_28b_odBoxOk 2
      ⟨4869, 4901, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_57 :
    m8b_28b_odBoxOk 2
      ⟨4901, 4933, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_58 :
    m8b_28b_odBoxOk 2
      ⟨4933, 4965, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_59 :
    m8b_28b_odBoxOk 2
      ⟨4965, 4997, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_60 :
    m8b_28b_odBoxOk 2
      ⟨4997, 5029, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_61 :
    m8b_28b_odBoxOk 2
      ⟨5029, 5061, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_62 :
    m8b_28b_odBoxOk 2
      ⟨5061, 5093, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_63 :
    m8b_28b_odBoxOk 2
      ⟨5093, 5125, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_64 :
    m8b_28b_odBoxOk 2
      ⟨5125, 5157, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_65 :
    m8b_28b_odBoxOk 2
      ⟨5157, 5189, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_66 :
    m8b_28b_odBoxOk 2
      ⟨5189, 5221, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_67 :
    m8b_28b_odBoxOk 2
      ⟨5221, 5253, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_68 :
    m8b_28b_odBoxOk 2
      ⟨5253, 5285, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_69 :
    m8b_28b_odBoxOk 2
      ⟨5285, 5317, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_70 :
    m8b_28b_odBoxOk 2
      ⟨5317, 5349, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_71 :
    m8b_28b_odBoxOk 2
      ⟨5349, 5381, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_72 :
    m8b_28b_odBoxOk 2
      ⟨5381, 5413, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_73 :
    m8b_28b_odBoxOk 2
      ⟨5413, 5445, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_74 :
    m8b_28b_odBoxOk 2
      ⟨5445, 5477, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_75 :
    m8b_28b_odBoxOk 2
      ⟨5477, 5509, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_76 :
    m8b_28b_odBoxOk 2
      ⟨5509, 5541, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_77 :
    m8b_28b_odBoxOk 2
      ⟨5541, 5573, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_78 :
    m8b_28b_odBoxOk 2
      ⟨5573, 5605, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_79 :
    m8b_28b_odBoxOk 2
      ⟨5605, 5637, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_80 :
    m8b_28b_odBoxOk 2
      ⟨5637, 5701, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_81 :
    m8b_28b_odBoxOk 2
      ⟨5701, 5741, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od2_g0_82 :
    m8b_28b_odBoxOk 2
      ⟨5741, 5781, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private def m8b_28b_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3301, 3365, 1024, 45, 11, 1, true⟩, ⟨3365, 3429, 1024, 45, 12, 1, true⟩,
   ⟨3429, 3493, 1024, 45, 13, 1, true⟩, ⟨3493, 3525, 1024, 45, 11, 1, true⟩,
   ⟨3525, 3557, 1024, 45, 12, 1, true⟩, ⟨3557, 3589, 1024, 45, 12, 1, true⟩,
   ⟨3589, 3605, 1024, 45, 12, 1, false⟩, ⟨3605, 3621, 1024, 45, 12, 1, false⟩,
   ⟨3621, 3637, 1024, 45, 12, 1, false⟩, ⟨3637, 3653, 1024, 45, 12, 1, false⟩,
   ⟨3653, 3669, 1024, 45, 12, 1, false⟩, ⟨3669, 3685, 1024, 45, 12, 1, false⟩,
   ⟨3685, 3701, 1024, 45, 12, 1, false⟩, ⟨3701, 3717, 1024, 45, 12, 1, false⟩,
   ⟨3717, 3733, 1024, 45, 12, 1, false⟩, ⟨3733, 3749, 1024, 45, 12, 1, false⟩,
   ⟨3749, 3765, 1024, 45, 12, 1, false⟩, ⟨3765, 3781, 1024, 45, 12, 1, false⟩,
   ⟨3781, 3797, 1024, 45, 12, 1, false⟩, ⟨3797, 3813, 1024, 45, 12, 1, false⟩,
   ⟨3813, 3829, 1024, 45, 12, 1, false⟩, ⟨3829, 3845, 1024, 45, 12, 1, false⟩,
   ⟨3845, 3861, 1024, 45, 12, 1, false⟩, ⟨3861, 3877, 1024, 45, 12, 1, false⟩,
   ⟨3877, 3893, 1024, 45, 12, 1, false⟩, ⟨3893, 3909, 1024, 45, 12, 1, false⟩,
   ⟨3909, 3941, 1024, 45, 15, 1, false⟩, ⟨3941, 3973, 1024, 45, 14, 1, false⟩,
   ⟨3973, 4005, 1024, 45, 14, 1, false⟩, ⟨4005, 4037, 1024, 45, 13, 1, false⟩,
   ⟨4037, 4069, 1024, 45, 13, 1, false⟩, ⟨4069, 4101, 1024, 45, 13, 1, false⟩,
   ⟨4101, 4133, 1024, 44, 13, 1, false⟩, ⟨4133, 4165, 1024, 44, 13, 1, false⟩,
   ⟨4165, 4197, 1024, 44, 13, 1, false⟩, ⟨4197, 4229, 1024, 44, 13, 1, false⟩,
   ⟨4229, 4261, 1024, 44, 13, 1, false⟩, ⟨4261, 4293, 1024, 44, 13, 1, false⟩,
   ⟨4293, 4325, 1024, 44, 13, 1, false⟩, ⟨4325, 4357, 1024, 44, 13, 1, false⟩,
   ⟨4357, 4389, 1024, 44, 13, 1, false⟩, ⟨4389, 4421, 1024, 44, 13, 1, false⟩,
   ⟨4421, 4453, 1024, 44, 13, 1, false⟩, ⟨4453, 4485, 1024, 44, 13, 1, false⟩,
   ⟨4485, 4517, 1024, 44, 13, 1, false⟩, ⟨4517, 4549, 1024, 44, 13, 1, false⟩,
   ⟨4549, 4581, 1024, 44, 13, 1, false⟩, ⟨4581, 4613, 1024, 44, 13, 1, false⟩,
   ⟨4613, 4645, 1024, 44, 13, 1, false⟩, ⟨4645, 4677, 1024, 44, 13, 1, false⟩,
   ⟨4677, 4709, 1024, 44, 13, 1, false⟩, ⟨4709, 4741, 1024, 44, 13, 1, false⟩,
   ⟨4741, 4773, 1024, 44, 13, 1, false⟩, ⟨4773, 4805, 1024, 44, 13, 1, false⟩,
   ⟨4805, 4837, 1024, 44, 13, 1, false⟩, ⟨4837, 4869, 1024, 44, 13, 1, false⟩,
   ⟨4869, 4901, 1024, 44, 12, 1, false⟩, ⟨4901, 4933, 1024, 44, 12, 1, false⟩,
   ⟨4933, 4965, 1024, 44, 12, 1, false⟩, ⟨4965, 4997, 1024, 44, 12, 1, false⟩]
private def m8b_28b_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4997, 5029, 1024, 44, 11, 1, false⟩, ⟨5029, 5061, 1024, 44, 11, 1, false⟩,
   ⟨5061, 5093, 1024, 44, 11, 1, false⟩, ⟨5093, 5125, 1024, 44, 11, 1, false⟩,
   ⟨5125, 5157, 1024, 43, 11, 1, false⟩, ⟨5157, 5189, 1024, 43, 11, 1, false⟩,
   ⟨5189, 5221, 1024, 43, 11, 1, false⟩, ⟨5221, 5253, 1024, 43, 11, 1, false⟩,
   ⟨5253, 5285, 1024, 43, 11, 1, false⟩, ⟨5285, 5317, 1024, 43, 11, 1, false⟩,
   ⟨5317, 5349, 1024, 43, 11, 1, false⟩, ⟨5349, 5381, 1024, 43, 10, 1, false⟩,
   ⟨5381, 5413, 1024, 43, 10, 1, false⟩, ⟨5413, 5445, 1024, 43, 10, 1, false⟩,
   ⟨5445, 5477, 1024, 43, 10, 1, false⟩, ⟨5477, 5509, 1024, 43, 10, 1, false⟩,
   ⟨5509, 5541, 1024, 43, 9, 1, false⟩, ⟨5541, 5573, 1024, 43, 9, 1, false⟩,
   ⟨5573, 5605, 1024, 43, 9, 1, false⟩, ⟨5605, 5637, 1024, 43, 9, 1, false⟩,
   ⟨5637, 5701, 1024, 43, 13, 1, false⟩, ⟨5701, 5741, 1024, 43, 9, 1, false⟩,
   ⟨5741, 5781, 1024, 43, 9, 1, false⟩]
private def m8b_28b_od2_g0_boxes : List OddFastBox :=
  m8b_28b_od2_g0_boxes_c0 ++ m8b_28b_od2_g0_boxes_c1
private theorem m8b_28b_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_28b_pPos m8b_28b_pNeg m8b_28b_pPosCol m8b_28b_pNegCol
      1032 1034 2685 2690 2000 2 48 1 5781 1024
      4997 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_28b_pPos m8b_28b_pNeg m8b_28b_pPosCol m8b_28b_pNegCol
      1032 1034 2685 2690 2000 2 48 1 5781 1024
      3301 1024 (m8b_28b_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_59 <|
  hr
private theorem m8b_28b_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_28b_pPos m8b_28b_pNeg m8b_28b_pPosCol m8b_28b_pNegCol
      1032 1034 2685 2690 2000 2 48 1 5781 1024
      4997 1024 m8b_28b_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od2_g0_82 <|
  checkOddSegFast_nil (by decide)
private theorem m8b_28b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_28b_pPos m8b_28b_pNeg m8b_28b_pPosCol m8b_28b_pNegCol
      1032 1034 2685 2690 2000 2 48 1 5781 1024
      3301 1024 m8b_28b_od2_g0_boxes = true :=
  m8b_28b_od2_g0_ok_s0 <|
  m8b_28b_od2_g0_ok_last

private theorem m8b_28b_od2_g0 :
    OnRect 1032 1034 2685 2690 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_28b_alpha 48 1 2
        3301 1024 5781 1024) :=
  m8b_28b_gOddSeg 2 3301 1024 (by decide) 5781 1024 (by decide)
    m8b_28b_od2_g0_boxes rfl m8b_28b_od2_g0_ok

private theorem m8b_28b_od3_g0_0 :
    m8b_28b_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_1 :
    m8b_28b_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_2 :
    m8b_28b_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_3 :
    m8b_28b_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_4 :
    m8b_28b_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_5 :
    m8b_28b_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_6 :
    m8b_28b_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_7 :
    m8b_28b_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_8 :
    m8b_28b_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_9 :
    m8b_28b_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_10 :
    m8b_28b_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_11 :
    m8b_28b_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_12 :
    m8b_28b_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_13 :
    m8b_28b_odBoxOk 3
      ⟨141, 142, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_14 :
    m8b_28b_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_15 :
    m8b_28b_odBoxOk 3
      ⟨143, 144, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_16 :
    m8b_28b_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_17 :
    m8b_28b_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_18 :
    m8b_28b_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_19 :
    m8b_28b_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_20 :
    m8b_28b_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_21 :
    m8b_28b_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_22 :
    m8b_28b_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_23 :
    m8b_28b_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_24 :
    m8b_28b_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_25 :
    m8b_28b_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_26 :
    m8b_28b_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_27 :
    m8b_28b_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_28 :
    m8b_28b_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_29 :
    m8b_28b_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_30 :
    m8b_28b_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_31 :
    m8b_28b_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_32 :
    m8b_28b_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_33 :
    m8b_28b_odBoxOk 3
      ⟨305, 307, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_34 :
    m8b_28b_odBoxOk 3
      ⟨307, 309, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_35 :
    m8b_28b_odBoxOk 3
      ⟨309, 311, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_36 :
    m8b_28b_odBoxOk 3
      ⟨311, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_37 :
    m8b_28b_odBoxOk 3
      ⟨313, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_38 :
    m8b_28b_odBoxOk 3
      ⟨315, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_39 :
    m8b_28b_odBoxOk 3
      ⟨317, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_40 :
    m8b_28b_odBoxOk 3
      ⟨319, 321, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_41 :
    m8b_28b_odBoxOk 3
      ⟨321, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_42 :
    m8b_28b_odBoxOk 3
      ⟨323, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_43 :
    m8b_28b_odBoxOk 3
      ⟨325, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_44 :
    m8b_28b_odBoxOk 3
      ⟨327, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_45 :
    m8b_28b_odBoxOk 3
      ⟨329, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_46 :
    m8b_28b_odBoxOk 3
      ⟨331, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_47 :
    m8b_28b_odBoxOk 3
      ⟨333, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_48 :
    m8b_28b_odBoxOk 3
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_49 :
    m8b_28b_odBoxOk 3
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_50 :
    m8b_28b_odBoxOk 3
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_51 :
    m8b_28b_odBoxOk 3
      ⟨341, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_52 :
    m8b_28b_odBoxOk 3
      ⟨343, 345, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_53 :
    m8b_28b_odBoxOk 3
      ⟨345, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_54 :
    m8b_28b_odBoxOk 3
      ⟨347, 349, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_55 :
    m8b_28b_odBoxOk 3
      ⟨349, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_56 :
    m8b_28b_odBoxOk 3
      ⟨351, 353, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_57 :
    m8b_28b_odBoxOk 3
      ⟨353, 357, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_58 :
    m8b_28b_odBoxOk 3
      ⟨357, 361, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_59 :
    m8b_28b_odBoxOk 3
      ⟨361, 365, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_60 :
    m8b_28b_odBoxOk 3
      ⟨365, 369, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_61 :
    m8b_28b_odBoxOk 3
      ⟨738, 745, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od3_g0_62 :
    m8b_28b_odBoxOk 3
      ⟨745, 752, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_28b_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 1, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 14, 1, true⟩,
   ⟨136, 137, 32, 44, 14, 1, true⟩, ⟨137, 138, 32, 44, 14, 1, true⟩,
   ⟨138, 139, 32, 44, 14, 1, true⟩, ⟨139, 140, 32, 44, 14, 1, true⟩,
   ⟨140, 141, 32, 44, 14, 1, true⟩, ⟨141, 142, 32, 44, 14, 1, true⟩,
   ⟨142, 143, 32, 44, 14, 1, true⟩, ⟨143, 144, 32, 44, 14, 1, true⟩,
   ⟨288, 289, 64, 44, 13, 1, false⟩, ⟨289, 290, 64, 44, 12, 1, false⟩,
   ⟨290, 291, 64, 44, 12, 1, false⟩, ⟨291, 292, 64, 44, 12, 1, false⟩,
   ⟨292, 293, 64, 44, 12, 1, false⟩, ⟨293, 294, 64, 44, 12, 1, false⟩,
   ⟨294, 295, 64, 44, 12, 1, false⟩, ⟨295, 296, 64, 44, 12, 1, false⟩,
   ⟨296, 297, 64, 44, 12, 1, false⟩, ⟨297, 298, 64, 44, 12, 1, false⟩,
   ⟨298, 299, 64, 44, 12, 1, false⟩, ⟨299, 300, 64, 44, 12, 1, false⟩,
   ⟨300, 301, 64, 44, 12, 1, false⟩, ⟨301, 302, 64, 44, 12, 1, false⟩,
   ⟨302, 303, 64, 44, 12, 1, false⟩, ⟨303, 304, 64, 44, 12, 1, false⟩,
   ⟨304, 305, 64, 44, 12, 1, false⟩, ⟨305, 307, 64, 44, 14, 1, false⟩,
   ⟨307, 309, 64, 44, 14, 1, false⟩, ⟨309, 311, 64, 44, 14, 1, false⟩,
   ⟨311, 313, 64, 44, 13, 1, false⟩, ⟨313, 315, 64, 44, 13, 1, false⟩,
   ⟨315, 317, 64, 44, 13, 1, false⟩, ⟨317, 319, 64, 44, 12, 1, false⟩,
   ⟨319, 321, 64, 44, 12, 1, false⟩, ⟨321, 323, 64, 43, 12, 1, false⟩,
   ⟨323, 325, 64, 43, 12, 1, false⟩, ⟨325, 327, 64, 43, 12, 1, false⟩,
   ⟨327, 329, 64, 43, 12, 1, false⟩, ⟨329, 331, 64, 43, 12, 1, false⟩,
   ⟨331, 333, 64, 43, 12, 1, false⟩, ⟨333, 335, 64, 43, 11, 1, false⟩,
   ⟨335, 337, 64, 43, 11, 1, false⟩, ⟨337, 339, 64, 43, 11, 1, false⟩,
   ⟨339, 341, 64, 43, 11, 1, false⟩, ⟨341, 343, 64, 43, 11, 1, false⟩,
   ⟨343, 345, 64, 43, 11, 1, false⟩, ⟨345, 347, 64, 43, 10, 1, false⟩,
   ⟨347, 349, 64, 43, 10, 1, false⟩, ⟨349, 351, 64, 43, 10, 1, false⟩,
   ⟨351, 353, 64, 43, 10, 1, false⟩, ⟨353, 357, 64, 43, 13, 1, false⟩,
   ⟨357, 361, 64, 43, 12, 1, false⟩, ⟨361, 365, 64, 43, 11, 1, false⟩,
   ⟨365, 369, 64, 43, 11, 1, false⟩, ⟨738, 745, 128, 43, 10, 1, false⟩,
   ⟨745, 752, 128, 43, 10, 1, false⟩]
private theorem m8b_28b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_28b_pPos m8b_28b_pNeg m8b_28b_pPosCol m8b_28b_pNegCol
      1032 1034 2685 2690 2000 3 48 1 752 128 128 32 m8b_28b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od3_g0_62 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_28b_od3_g0 :
    OnRect 1032 1034 2685 2690 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_28b_alpha 48 1 3
        128 32 752 128) :=
  m8b_28b_gOddSeg 3 128 32 (by decide) 752 128 (by decide)
    m8b_28b_od3_g0_boxes rfl m8b_28b_od3_g0_ok

private theorem m8b_28b_od4_g0_0 :
    m8b_28b_odBoxOk 4
      ⟨5882, 5927, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_1 :
    m8b_28b_odBoxOk 4
      ⟨5927, 5972, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_2 :
    m8b_28b_odBoxOk 4
      ⟨11944, 11989, 2048, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_3 :
    m8b_28b_odBoxOk 4
      ⟨11989, 12034, 2048, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_4 :
    m8b_28b_odBoxOk 4
      ⟨12034, 12079, 2048, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_5 :
    m8b_28b_odBoxOk 4
      ⟨12079, 12124, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_6 :
    m8b_28b_odBoxOk 4
      ⟨12124, 12169, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_7 :
    m8b_28b_odBoxOk 4
      ⟨12169, 12214, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_8 :
    m8b_28b_odBoxOk 4
      ⟨12214, 12259, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_9 :
    m8b_28b_odBoxOk 4
      ⟨12259, 12304, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_10 :
    m8b_28b_odBoxOk 4
      ⟨24608, 24653, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_11 :
    m8b_28b_odBoxOk 4
      ⟨24653, 24698, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_12 :
    m8b_28b_odBoxOk 4
      ⟨24698, 24743, 4096, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_13 :
    m8b_28b_odBoxOk 4
      ⟨24743, 24788, 4096, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_14 :
    m8b_28b_odBoxOk 4
      ⟨24788, 24833, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_15 :
    m8b_28b_odBoxOk 4
      ⟨24833, 24878, 4096, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_16 :
    m8b_28b_odBoxOk 4
      ⟨49756, 49801, 8192, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_17 :
    m8b_28b_odBoxOk 4
      ⟨49801, 49846, 8192, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_18 :
    m8b_28b_odBoxOk 4
      ⟨49846, 49891, 8192, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_19 :
    m8b_28b_odBoxOk 4
      ⟨49891, 49936, 8192, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_20 :
    m8b_28b_odBoxOk 4
      ⟨49936, 49981, 8192, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_21 :
    m8b_28b_odBoxOk 4
      ⟨49981, 50026, 8192, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_22 :
    m8b_28b_odBoxOk 4
      ⟨50026, 50071, 8192, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_23 :
    m8b_28b_odBoxOk 4
      ⟨50071, 50116, 8192, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_24 :
    m8b_28b_odBoxOk 4
      ⟨50116, 50161, 8192, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_25 :
    m8b_28b_odBoxOk 4
      ⟨50161, 50206, 8192, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_26 :
    m8b_28b_odBoxOk 4
      ⟨50206, 50251, 8192, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_27 :
    m8b_28b_odBoxOk 4
      ⟨50251, 50341, 8192, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_28 :
    m8b_28b_odBoxOk 4
      ⟨50341, 50431, 8192, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_29 :
    m8b_28b_odBoxOk 4
      ⟨50431, 50521, 8192, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_30 :
    m8b_28b_odBoxOk 4
      ⟨50521, 50611, 8192, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_31 :
    m8b_28b_odBoxOk 4
      ⟨50611, 50701, 8192, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_32 :
    m8b_28b_odBoxOk 4
      ⟨50701, 50881, 8192, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_33 :
    m8b_28b_odBoxOk 4
      ⟨50881, 51061, 8192, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_34 :
    m8b_28b_odBoxOk 4
      ⟨51061, 51241, 8192, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_35 :
    m8b_28b_odBoxOk 4
      ⟨51241, 51421, 8192, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_36 :
    m8b_28b_odBoxOk 4
      ⟨51421, 51601, 8192, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_37 :
    m8b_28b_odBoxOk 4
      ⟨51601, 51781, 8192, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_38 :
    m8b_28b_odBoxOk 4
      ⟨51781, 51961, 8192, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_39 :
    m8b_28b_odBoxOk 4
      ⟨51961, 52141, 8192, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_40 :
    m8b_28b_odBoxOk 4
      ⟨52141, 52501, 8192, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_g0_41 :
    m8b_28b_odBoxOk 4
      ⟨52501, 52816, 8192, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_28b_od4_g0_boxes : List OddFastBox :=
  [⟨5882, 5927, 1024, 43, 11, 1, false⟩, ⟨5927, 5972, 1024, 43, 11, 1, false⟩,
   ⟨11944, 11989, 2048, 43, 10, 1, false⟩, ⟨11989, 12034, 2048, 43, 10, 1, false⟩,
   ⟨12034, 12079, 2048, 43, 10, 1, false⟩, ⟨12079, 12124, 2048, 43, 11, 1, false⟩,
   ⟨12124, 12169, 2048, 43, 11, 1, false⟩, ⟨12169, 12214, 2048, 43, 11, 1, false⟩,
   ⟨12214, 12259, 2048, 43, 11, 1, false⟩, ⟨12259, 12304, 2048, 43, 13, 1, false⟩,
   ⟨24608, 24653, 4096, 42, 11, 1, false⟩, ⟨24653, 24698, 4096, 42, 11, 1, false⟩,
   ⟨24698, 24743, 4096, 42, 12, 1, false⟩, ⟨24743, 24788, 4096, 42, 12, 1, false⟩,
   ⟨24788, 24833, 4096, 42, 13, 1, false⟩, ⟨24833, 24878, 4096, 42, 15, 1, false⟩,
   ⟨49756, 49801, 8192, 48, 13, 1, false⟩, ⟨49801, 49846, 8192, 48, 13, 1, false⟩,
   ⟨49846, 49891, 8192, 48, 14, 1, false⟩, ⟨49891, 49936, 8192, 48, 15, 1, false⟩,
   ⟨49936, 49981, 8192, 48, 15, 1, false⟩, ⟨49981, 50026, 8192, 48, 15, 1, false⟩,
   ⟨50026, 50071, 8192, 48, 15, 1, false⟩, ⟨50071, 50116, 8192, 48, 14, 1, false⟩,
   ⟨50116, 50161, 8192, 48, 14, 1, false⟩, ⟨50161, 50206, 8192, 48, 13, 1, false⟩,
   ⟨50206, 50251, 8192, 48, 13, 1, false⟩, ⟨50251, 50341, 8192, 42, 14, 1, false⟩,
   ⟨50341, 50431, 8192, 42, 13, 1, false⟩, ⟨50431, 50521, 8192, 42, 12, 1, false⟩,
   ⟨50521, 50611, 8192, 42, 12, 1, false⟩, ⟨50611, 50701, 8192, 42, 11, 1, false⟩,
   ⟨50701, 50881, 8192, 42, 14, 1, false⟩, ⟨50881, 51061, 8192, 42, 12, 1, false⟩,
   ⟨51061, 51241, 8192, 42, 11, 1, false⟩, ⟨51241, 51421, 8192, 42, 11, 1, false⟩,
   ⟨51421, 51601, 8192, 42, 11, 1, false⟩, ⟨51601, 51781, 8192, 42, 10, 1, false⟩,
   ⟨51781, 51961, 8192, 42, 10, 1, false⟩, ⟨51961, 52141, 8192, 42, 9, 1, false⟩,
   ⟨52141, 52501, 8192, 42, 12, 1, false⟩, ⟨52501, 52816, 8192, 42, 10, 1, false⟩]
private theorem m8b_28b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_28b_pPos m8b_28b_pNeg m8b_28b_pPosCol m8b_28b_pNegCol
      1032 1034 2685 2690 2000 4 48 1 52816 8192 5882 1024 m8b_28b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od4_g0_41 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_28b_od4_g0 :
    OnRect 1032 1034 2685 2690 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_28b_alpha 48 1 4
        5882 1024 52816 8192) :=
  m8b_28b_gOddSeg 4 5882 1024 (by decide) 52816 8192 (by decide)
    m8b_28b_od4_g0_boxes rfl m8b_28b_od4_g0_ok

private theorem m8b_28b_od5_g0_0 :
    m8b_28b_odBoxOk 5
      ⟨6441, 6473, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_1 :
    m8b_28b_odBoxOk 5
      ⟨6473, 6505, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_2 :
    m8b_28b_odBoxOk 5
      ⟨6505, 6537, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_3 :
    m8b_28b_odBoxOk 5
      ⟨6537, 6569, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_4 :
    m8b_28b_odBoxOk 5
      ⟨6569, 6601, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_5 :
    m8b_28b_odBoxOk 5
      ⟨6601, 6633, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_6 :
    m8b_28b_odBoxOk 5
      ⟨6633, 6665, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_7 :
    m8b_28b_odBoxOk 5
      ⟨6665, 6697, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_8 :
    m8b_28b_odBoxOk 5
      ⟨6697, 6729, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_9 :
    m8b_28b_odBoxOk 5
      ⟨6729, 6761, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_10 :
    m8b_28b_odBoxOk 5
      ⟨6761, 6793, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_11 :
    m8b_28b_odBoxOk 5
      ⟨6793, 6825, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_12 :
    m8b_28b_odBoxOk 5
      ⟨6825, 6857, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_13 :
    m8b_28b_odBoxOk 5
      ⟨6857, 6889, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_14 :
    m8b_28b_odBoxOk 5
      ⟨6889, 6921, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_15 :
    m8b_28b_odBoxOk 5
      ⟨6921, 6953, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_16 :
    m8b_28b_odBoxOk 5
      ⟨6953, 6985, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_17 :
    m8b_28b_odBoxOk 5
      ⟨6985, 7017, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_18 :
    m8b_28b_odBoxOk 5
      ⟨7017, 7049, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_19 :
    m8b_28b_odBoxOk 5
      ⟨7049, 7081, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_20 :
    m8b_28b_odBoxOk 5
      ⟨7081, 7113, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_21 :
    m8b_28b_odBoxOk 5
      ⟨7113, 7145, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_22 :
    m8b_28b_odBoxOk 5
      ⟨7145, 7177, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_23 :
    m8b_28b_odBoxOk 5
      ⟨7177, 7209, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_24 :
    m8b_28b_odBoxOk 5
      ⟨7209, 7241, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_25 :
    m8b_28b_odBoxOk 5
      ⟨7241, 7273, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_26 :
    m8b_28b_odBoxOk 5
      ⟨7273, 7305, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_27 :
    m8b_28b_odBoxOk 5
      ⟨7305, 7337, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_28 :
    m8b_28b_odBoxOk 5
      ⟨7337, 7369, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_29 :
    m8b_28b_odBoxOk 5
      ⟨7369, 7401, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_30 :
    m8b_28b_odBoxOk 5
      ⟨7401, 7433, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_31 :
    m8b_28b_odBoxOk 5
      ⟨7433, 7465, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_32 :
    m8b_28b_odBoxOk 5
      ⟨7465, 7497, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_33 :
    m8b_28b_odBoxOk 5
      ⟨7497, 7529, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_34 :
    m8b_28b_odBoxOk 5
      ⟨7529, 7561, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_35 :
    m8b_28b_odBoxOk 5
      ⟨7561, 7593, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od5_g0_36 :
    m8b_28b_odBoxOk 5
      ⟨7593, 7641, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_28b_od5_g0_boxes : List OddFastBox :=
  [⟨6441, 6473, 1024, 42, 10, 1, true⟩, ⟨6473, 6505, 1024, 42, 10, 1, true⟩,
   ⟨6505, 6537, 1024, 42, 10, 1, true⟩, ⟨6537, 6569, 1024, 42, 10, 1, true⟩,
   ⟨6569, 6601, 1024, 42, 10, 1, true⟩, ⟨6601, 6633, 1024, 42, 10, 1, true⟩,
   ⟨6633, 6665, 1024, 42, 10, 1, true⟩, ⟨6665, 6697, 1024, 42, 11, 1, false⟩,
   ⟨6697, 6729, 1024, 42, 11, 1, false⟩, ⟨6729, 6761, 1024, 42, 11, 1, false⟩,
   ⟨6761, 6793, 1024, 42, 11, 1, false⟩, ⟨6793, 6825, 1024, 42, 10, 1, false⟩,
   ⟨6825, 6857, 1024, 42, 10, 1, false⟩, ⟨6857, 6889, 1024, 42, 10, 1, false⟩,
   ⟨6889, 6921, 1024, 42, 10, 1, false⟩, ⟨6921, 6953, 1024, 42, 10, 1, false⟩,
   ⟨6953, 6985, 1024, 42, 10, 1, false⟩, ⟨6985, 7017, 1024, 42, 10, 1, false⟩,
   ⟨7017, 7049, 1024, 42, 10, 1, false⟩, ⟨7049, 7081, 1024, 42, 10, 1, false⟩,
   ⟨7081, 7113, 1024, 42, 10, 1, false⟩, ⟨7113, 7145, 1024, 42, 10, 1, false⟩,
   ⟨7145, 7177, 1024, 42, 10, 1, false⟩, ⟨7177, 7209, 1024, 41, 10, 1, false⟩,
   ⟨7209, 7241, 1024, 41, 10, 1, false⟩, ⟨7241, 7273, 1024, 41, 10, 1, false⟩,
   ⟨7273, 7305, 1024, 41, 10, 1, false⟩, ⟨7305, 7337, 1024, 41, 10, 1, false⟩,
   ⟨7337, 7369, 1024, 41, 10, 1, false⟩, ⟨7369, 7401, 1024, 41, 10, 1, false⟩,
   ⟨7401, 7433, 1024, 41, 10, 1, false⟩, ⟨7433, 7465, 1024, 41, 10, 1, false⟩,
   ⟨7465, 7497, 1024, 41, 10, 1, false⟩, ⟨7497, 7529, 1024, 41, 10, 1, false⟩,
   ⟨7529, 7561, 1024, 41, 10, 1, false⟩, ⟨7561, 7593, 1024, 41, 9, 1, false⟩,
   ⟨7593, 7641, 1024, 41, 10, 1, false⟩]
private theorem m8b_28b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_28b_pPos m8b_28b_pNeg m8b_28b_pPosCol m8b_28b_pNegCol
      1032 1034 2685 2690 2000 5 48 1 7641 1024 6441 1024 m8b_28b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od5_g0_36 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_28b_od5_g0 :
    OnRect 1032 1034 2685 2690 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_28b_alpha 48 1 5
        6441 1024 7641 1024) :=
  m8b_28b_gOddSeg 5 6441 1024 (by decide) 7641 1024 (by decide)
    m8b_28b_od5_g0_boxes rfl m8b_28b_od5_g0_ok

private theorem m8b_28b_od6_g0_0 :
    m8b_28b_odBoxOk 6
      ⟨3775, 3789, 512, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od6_g0_1 :
    m8b_28b_odBoxOk 6
      ⟨3789, 3803, 512, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od6_g0_2 :
    m8b_28b_odBoxOk 6
      ⟨3803, 3817, 512, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od6_g0_3 :
    m8b_28b_odBoxOk 6
      ⟨3817, 3831, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od6_g0_4 :
    m8b_28b_odBoxOk 6
      ⟨3831, 3845, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od6_g0_5 :
    m8b_28b_odBoxOk 6
      ⟨3845, 3859, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od6_g0_6 :
    m8b_28b_odBoxOk 6
      ⟨3859, 3873, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od6_g0_7 :
    m8b_28b_odBoxOk 6
      ⟨3873, 3887, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od6_g0_8 :
    m8b_28b_odBoxOk 6
      ⟨3887, 3901, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od6_g0_9 :
    m8b_28b_odBoxOk 6
      ⟨3901, 3915, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od6_g0_10 :
    m8b_28b_odBoxOk 6
      ⟨3915, 3929, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od6_g0_11 :
    m8b_28b_odBoxOk 6
      ⟨3929, 3943, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od6_g0_12 :
    m8b_28b_odBoxOk 6
      ⟨3943, 3957, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od6_g0_13 :
    m8b_28b_odBoxOk 6
      ⟨3957, 3971, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od6_g0_14 :
    m8b_28b_odBoxOk 6
      ⟨3971, 3985, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od6_g0_15 :
    m8b_28b_odBoxOk 6
      ⟨3985, 3999, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_28b_od6_g0_boxes : List OddFastBox :=
  [⟨3775, 3789, 512, 41, 10, 1, true⟩, ⟨3789, 3803, 512, 41, 10, 1, true⟩,
   ⟨3803, 3817, 512, 41, 10, 1, true⟩, ⟨3817, 3831, 512, 41, 11, 1, true⟩,
   ⟨3831, 3845, 512, 41, 11, 1, true⟩, ⟨3845, 3859, 512, 41, 12, 1, false⟩,
   ⟨3859, 3873, 512, 41, 13, 1, false⟩, ⟨3873, 3887, 512, 41, 14, 1, false⟩,
   ⟨3887, 3901, 512, 41, 15, 1, false⟩, ⟨3901, 3915, 512, 41, 14, 1, false⟩,
   ⟨3915, 3929, 512, 41, 12, 1, false⟩, ⟨3929, 3943, 512, 41, 12, 1, false⟩,
   ⟨3943, 3957, 512, 41, 11, 1, false⟩, ⟨3957, 3971, 512, 41, 11, 1, false⟩,
   ⟨3971, 3985, 512, 41, 10, 1, false⟩, ⟨3985, 3999, 512, 41, 10, 1, false⟩]
private theorem m8b_28b_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_28b_pPos m8b_28b_pNeg m8b_28b_pPosCol m8b_28b_pNegCol
      1032 1034 2685 2690 2000 6 48 1 3999 512 3775 512 m8b_28b_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od6_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od6_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od6_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od6_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od6_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od6_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od6_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_28b_od6_g0 :
    OnRect 1032 1034 2685 2690 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_28b_alpha 48 1 6
        3775 512 3999 512) :=
  m8b_28b_gOddSeg 6 3775 512 (by decide) 3999 512 (by decide)
    m8b_28b_od6_g0_boxes rfl m8b_28b_od6_g0_ok

private theorem m8b_28b_od8_g0_0 :
    m8b_28b_odBoxOk 8
      ⟨10391, 10407, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od8_g0_1 :
    m8b_28b_odBoxOk 8
      ⟨10407, 10423, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od8_g0_2 :
    m8b_28b_odBoxOk 8
      ⟨10423, 10439, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od8_g0_3 :
    m8b_28b_odBoxOk 8
      ⟨10439, 10455, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od8_g0_4 :
    m8b_28b_odBoxOk 8
      ⟨10455, 10471, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od8_g0_5 :
    m8b_28b_odBoxOk 8
      ⟨10471, 10487, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od8_g0_6 :
    m8b_28b_odBoxOk 8
      ⟨10487, 10503, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od8_g0_7 :
    m8b_28b_odBoxOk 8
      ⟨10503, 10519, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private def m8b_28b_od8_g0_boxes : List OddFastBox :=
  [⟨10391, 10407, 1024, 38, 9, 1, false⟩, ⟨10407, 10423, 1024, 38, 9, 1, false⟩,
   ⟨10423, 10439, 1024, 38, 9, 1, false⟩, ⟨10439, 10455, 1024, 38, 9, 1, false⟩,
   ⟨10455, 10471, 1024, 38, 9, 1, false⟩, ⟨10471, 10487, 1024, 38, 9, 1, false⟩,
   ⟨10487, 10503, 1024, 38, 9, 1, false⟩, ⟨10503, 10519, 1024, 38, 9, 1, false⟩]
private theorem m8b_28b_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_28b_pPos m8b_28b_pNeg m8b_28b_pPosCol m8b_28b_pNegCol
      1032 1034 2685 2690 2000 8 48 1 10519 1024 10391 1024 m8b_28b_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od8_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od8_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od8_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od8_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28b_od8_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_28b_od8_g0 :
    OnRect 1032 1034 2685 2690 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_28b_alpha 48 1 8
        10391 1024 10519 1024) :=
  m8b_28b_gOddSeg 8 10391 1024 (by decide) 10519 1024 (by decide)
    m8b_28b_od8_g0_boxes rfl m8b_28b_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
