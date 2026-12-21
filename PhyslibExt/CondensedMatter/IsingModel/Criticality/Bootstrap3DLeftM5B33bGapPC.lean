/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B33bCore

/-!
# Tile-level gap boxes for `m5b_33b` (windows the parent `pcp081` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m5b_33b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m5b_33b_m11 m5b_33b_m12 m5b_33b_m22
      m5b_33b_m11Col m5b_33b_m12Col m5b_33b_m22Col
      m5b_33b_hsI m5b_33b_hσI m5b_33b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1021 1024 2635 2640 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_33b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_33b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m5b_33b_m11 m5b_33b_m12 m5b_33b_m22
    m5b_33b_m11Col m5b_33b_m12Col m5b_33b_m22Col
    (by decide) (by decide) (by decide) m5b_33b_mat_ok
    m5b_33b_m11Col_ok m5b_33b_m12Col_ok m5b_33b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m5b_33b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m5b_33b_pPos m5b_33b_pNeg
      m5b_33b_pPosCol m5b_33b_pNegCol
      1021 1024 2635 2640 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1021 1024 2635 2640 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_33b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m5b_33b_δ0I.Mem s35_scale
      (((2635 + 2640 - (1021 + 1024) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m5b_33b_hδI.Mem s35_scale
      (((2640 - 2635 + (1024 - 1021) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_33b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_33b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m5b_33b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m5b_33b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_33b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m5b_33b_psi_ok
    m5b_33b_pPosCol_ok m5b_33b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m5b_33b_ev6_g0_0 :
    m5b_33b_evBoxOk 6
      ⟨1792, 1793, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev6_g0_1 :
    m5b_33b_evBoxOk 6
      ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev6_g0_2 :
    m5b_33b_evBoxOk 6
      ⟨1795, 1796, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private def m5b_33b_ev6_g0_boxes : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 6, 1⟩, ⟨1793, 1795, 256, 21, 6, 1⟩, ⟨1795, 1796, 256, 25, 5, 1⟩]
private theorem m5b_33b_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m5b_33b_m11 m5b_33b_m12 m5b_33b_m22
      m5b_33b_m11Col m5b_33b_m12Col m5b_33b_m22Col
      m5b_33b_hsI m5b_33b_hσI m5b_33b_heI
      6 48 1 1796 256 1792 256 m5b_33b_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m5b_33b_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_33b_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_33b_ev6_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m5b_33b_ev6_g0 :
    OnRect 1021 1024 2635 2640 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_33b_alpha 48 1 6
        1792 256 1796 256) :=
  m5b_33b_gEvenSeg 6 1792 256 (by decide) 1796 256 (by decide)
    m5b_33b_ev6_g0_boxes rfl m5b_33b_ev6_g0_ok

private theorem m5b_33b_od2_g0_0 :
    m5b_33b_odBoxOk 2
      ⟨3387, 3451, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_1 :
    m5b_33b_odBoxOk 2
      ⟨3451, 3483, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_2 :
    m5b_33b_odBoxOk 2
      ⟨3483, 3515, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_3 :
    m5b_33b_odBoxOk 2
      ⟨3515, 3547, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_4 :
    m5b_33b_odBoxOk 2
      ⟨3547, 3579, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_5 :
    m5b_33b_odBoxOk 2
      ⟨3579, 3611, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_6 :
    m5b_33b_odBoxOk 2
      ⟨3611, 3627, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_7 :
    m5b_33b_odBoxOk 2
      ⟨3627, 3643, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_8 :
    m5b_33b_odBoxOk 2
      ⟨3643, 3659, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_9 :
    m5b_33b_odBoxOk 2
      ⟨3659, 3675, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_10 :
    m5b_33b_odBoxOk 2
      ⟨3675, 3691, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_11 :
    m5b_33b_odBoxOk 2
      ⟨3691, 3707, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_12 :
    m5b_33b_odBoxOk 2
      ⟨3707, 3723, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_13 :
    m5b_33b_odBoxOk 2
      ⟨3723, 3739, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_14 :
    m5b_33b_odBoxOk 2
      ⟨3739, 3771, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_15 :
    m5b_33b_odBoxOk 2
      ⟨3771, 3803, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_16 :
    m5b_33b_odBoxOk 2
      ⟨3803, 3835, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_17 :
    m5b_33b_odBoxOk 2
      ⟨3835, 3867, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_18 :
    m5b_33b_odBoxOk 2
      ⟨3867, 3899, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_19 :
    m5b_33b_odBoxOk 2
      ⟨3899, 3931, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_20 :
    m5b_33b_odBoxOk 2
      ⟨3931, 3963, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_21 :
    m5b_33b_odBoxOk 2
      ⟨3963, 3995, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_22 :
    m5b_33b_odBoxOk 2
      ⟨3995, 4027, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_23 :
    m5b_33b_odBoxOk 2
      ⟨4027, 4059, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_24 :
    m5b_33b_odBoxOk 2
      ⟨4059, 4091, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_25 :
    m5b_33b_odBoxOk 2
      ⟨4091, 4123, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_26 :
    m5b_33b_odBoxOk 2
      ⟨4123, 4155, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_27 :
    m5b_33b_odBoxOk 2
      ⟨4155, 4187, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_28 :
    m5b_33b_odBoxOk 2
      ⟨4187, 4219, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_29 :
    m5b_33b_odBoxOk 2
      ⟨4219, 4251, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_30 :
    m5b_33b_odBoxOk 2
      ⟨4251, 4267, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_31 :
    m5b_33b_odBoxOk 2
      ⟨4267, 4283, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_32 :
    m5b_33b_odBoxOk 2
      ⟨4283, 4299, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_33 :
    m5b_33b_odBoxOk 2
      ⟨4299, 4315, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_34 :
    m5b_33b_odBoxOk 2
      ⟨4315, 4331, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_35 :
    m5b_33b_odBoxOk 2
      ⟨4331, 4347, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_36 :
    m5b_33b_odBoxOk 2
      ⟨4347, 4363, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_37 :
    m5b_33b_odBoxOk 2
      ⟨4363, 4379, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_38 :
    m5b_33b_odBoxOk 2
      ⟨4379, 4395, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_39 :
    m5b_33b_odBoxOk 2
      ⟨4395, 4411, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_40 :
    m5b_33b_odBoxOk 2
      ⟨4411, 4427, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_41 :
    m5b_33b_odBoxOk 2
      ⟨4427, 4443, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_42 :
    m5b_33b_odBoxOk 2
      ⟨4443, 4451, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_43 :
    m5b_33b_odBoxOk 2
      ⟨4451, 4459, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_44 :
    m5b_33b_odBoxOk 2
      ⟨4459, 4467, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_45 :
    m5b_33b_odBoxOk 2
      ⟨4467, 4475, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_46 :
    m5b_33b_odBoxOk 2
      ⟨4475, 4483, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_47 :
    m5b_33b_odBoxOk 2
      ⟨4483, 4491, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_48 :
    m5b_33b_odBoxOk 2
      ⟨4491, 4499, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_49 :
    m5b_33b_odBoxOk 2
      ⟨4499, 4507, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_50 :
    m5b_33b_odBoxOk 2
      ⟨4507, 4515, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_51 :
    m5b_33b_odBoxOk 2
      ⟨4515, 4531, 1024, 44, 16, 2, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_52 :
    m5b_33b_odBoxOk 2
      ⟨4531, 4547, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_53 :
    m5b_33b_odBoxOk 2
      ⟨4547, 4563, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_54 :
    m5b_33b_odBoxOk 2
      ⟨4563, 4579, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_55 :
    m5b_33b_odBoxOk 2
      ⟨4579, 4595, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_56 :
    m5b_33b_odBoxOk 2
      ⟨4595, 4611, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_57 :
    m5b_33b_odBoxOk 2
      ⟨4611, 4627, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_58 :
    m5b_33b_odBoxOk 2
      ⟨4627, 4643, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_59 :
    m5b_33b_odBoxOk 2
      ⟨4643, 4659, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_60 :
    m5b_33b_odBoxOk 2
      ⟨4659, 4691, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_61 :
    m5b_33b_odBoxOk 2
      ⟨4691, 4723, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_62 :
    m5b_33b_odBoxOk 2
      ⟨4723, 4755, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_63 :
    m5b_33b_odBoxOk 2
      ⟨4755, 4787, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_64 :
    m5b_33b_odBoxOk 2
      ⟨4787, 4819, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_65 :
    m5b_33b_odBoxOk 2
      ⟨4819, 4851, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_66 :
    m5b_33b_odBoxOk 2
      ⟨4851, 4883, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_67 :
    m5b_33b_odBoxOk 2
      ⟨4883, 4915, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_68 :
    m5b_33b_odBoxOk 2
      ⟨4915, 4947, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_69 :
    m5b_33b_odBoxOk 2
      ⟨4947, 5011, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_g0_70 :
    m5b_33b_odBoxOk 2
      ⟨5011, 5019, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
private def m5b_33b_od2_g0_boxes : List OddFastBox :=
  [⟨3387, 3451, 1024, 45, 12, 1, true⟩, ⟨3451, 3483, 1024, 45, 11, 1, true⟩,
   ⟨3483, 3515, 1024, 45, 12, 1, true⟩, ⟨3515, 3547, 1024, 45, 12, 1, true⟩,
   ⟨3547, 3579, 1024, 45, 12, 1, true⟩, ⟨3579, 3611, 1024, 45, 12, 1, true⟩,
   ⟨3611, 3627, 1024, 45, 12, 1, false⟩, ⟨3627, 3643, 1024, 45, 12, 1, false⟩,
   ⟨3643, 3659, 1024, 45, 12, 1, false⟩, ⟨3659, 3675, 1024, 45, 12, 1, false⟩,
   ⟨3675, 3691, 1024, 45, 12, 1, false⟩, ⟨3691, 3707, 1024, 45, 12, 1, false⟩,
   ⟨3707, 3723, 1024, 45, 12, 1, false⟩, ⟨3723, 3739, 1024, 45, 12, 1, false⟩,
   ⟨3739, 3771, 1024, 45, 15, 1, false⟩, ⟨3771, 3803, 1024, 45, 14, 1, false⟩,
   ⟨3803, 3835, 1024, 45, 13, 1, false⟩, ⟨3835, 3867, 1024, 45, 13, 1, false⟩,
   ⟨3867, 3899, 1024, 45, 13, 1, false⟩, ⟨3899, 3931, 1024, 45, 13, 1, false⟩,
   ⟨3931, 3963, 1024, 45, 12, 1, false⟩, ⟨3963, 3995, 1024, 45, 12, 1, false⟩,
   ⟨3995, 4027, 1024, 45, 12, 1, false⟩, ⟨4027, 4059, 1024, 45, 12, 1, false⟩,
   ⟨4059, 4091, 1024, 45, 12, 1, false⟩, ⟨4091, 4123, 1024, 45, 12, 1, false⟩,
   ⟨4123, 4155, 1024, 44, 13, 1, false⟩, ⟨4155, 4187, 1024, 44, 13, 1, false⟩,
   ⟨4187, 4219, 1024, 44, 13, 1, false⟩, ⟨4219, 4251, 1024, 44, 14, 1, false⟩,
   ⟨4251, 4267, 1024, 44, 12, 1, false⟩, ⟨4267, 4283, 1024, 44, 12, 1, false⟩,
   ⟨4283, 4299, 1024, 44, 12, 1, false⟩, ⟨4299, 4315, 1024, 44, 12, 1, false⟩,
   ⟨4315, 4331, 1024, 44, 13, 1, false⟩, ⟨4331, 4347, 1024, 44, 13, 1, false⟩,
   ⟨4347, 4363, 1024, 44, 13, 1, false⟩, ⟨4363, 4379, 1024, 44, 13, 1, false⟩,
   ⟨4379, 4395, 1024, 44, 14, 1, false⟩, ⟨4395, 4411, 1024, 44, 14, 1, false⟩,
   ⟨4411, 4427, 1024, 44, 15, 1, false⟩, ⟨4427, 4443, 1024, 44, 16, 1, false⟩,
   ⟨4443, 4451, 1024, 44, 14, 1, false⟩, ⟨4451, 4459, 1024, 44, 14, 1, false⟩,
   ⟨4459, 4467, 1024, 44, 14, 1, false⟩, ⟨4467, 4475, 1024, 44, 14, 1, false⟩,
   ⟨4475, 4483, 1024, 44, 14, 1, false⟩, ⟨4483, 4491, 1024, 44, 14, 1, false⟩,
   ⟨4491, 4499, 1024, 44, 14, 1, false⟩, ⟨4499, 4507, 1024, 44, 14, 1, false⟩,
   ⟨4507, 4515, 1024, 44, 14, 1, false⟩, ⟨4515, 4531, 1024, 44, 16, 2, false⟩,
   ⟨4531, 4547, 1024, 44, 15, 1, false⟩, ⟨4547, 4563, 1024, 44, 14, 1, false⟩,
   ⟨4563, 4579, 1024, 44, 14, 1, false⟩, ⟨4579, 4595, 1024, 44, 13, 1, false⟩,
   ⟨4595, 4611, 1024, 44, 13, 1, false⟩, ⟨4611, 4627, 1024, 44, 12, 1, false⟩,
   ⟨4627, 4643, 1024, 44, 12, 1, false⟩, ⟨4643, 4659, 1024, 44, 12, 1, false⟩,
   ⟨4659, 4691, 1024, 44, 14, 1, false⟩, ⟨4691, 4723, 1024, 44, 12, 1, false⟩,
   ⟨4723, 4755, 1024, 44, 12, 1, false⟩, ⟨4755, 4787, 1024, 44, 11, 1, false⟩,
   ⟨4787, 4819, 1024, 44, 11, 1, false⟩, ⟨4819, 4851, 1024, 44, 11, 1, false⟩,
   ⟨4851, 4883, 1024, 44, 11, 1, false⟩, ⟨4883, 4915, 1024, 44, 10, 1, false⟩,
   ⟨4915, 4947, 1024, 44, 10, 1, false⟩, ⟨4947, 5011, 1024, 44, 12, 1, false⟩,
   ⟨5011, 5019, 1024, 44, 9, 1, false⟩]
private theorem m5b_33b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_33b_pPos m5b_33b_pNeg m5b_33b_pPosCol m5b_33b_pNegCol
      1021 1024 2635 2640 2000 2 48 1 5019 1024 3387 1024 m5b_33b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od2_g0_70 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_33b_od2_g0 :
    OnRect 1021 1024 2635 2640 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_33b_alpha 48 1 2
        3387 1024 5019 1024) :=
  m5b_33b_gOddSeg 2 3387 1024 (by decide) 5019 1024 (by decide)
    m5b_33b_od2_g0_boxes rfl m5b_33b_od2_g0_ok

private theorem m5b_33b_od3_g0_0 :
    m5b_33b_odBoxOk 3
      ⟨2155, 2187, 512, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_1 :
    m5b_33b_odBoxOk 3
      ⟨2187, 2203, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_2 :
    m5b_33b_odBoxOk 3
      ⟨2203, 2219, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_3 :
    m5b_33b_odBoxOk 3
      ⟨2219, 2235, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_4 :
    m5b_33b_odBoxOk 3
      ⟨2235, 2251, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_5 :
    m5b_33b_odBoxOk 3
      ⟨2251, 2267, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_6 :
    m5b_33b_odBoxOk 3
      ⟨2267, 2283, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_7 :
    m5b_33b_odBoxOk 3
      ⟨2283, 2299, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_8 :
    m5b_33b_odBoxOk 3
      ⟨2299, 2315, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_9 :
    m5b_33b_odBoxOk 3
      ⟨2315, 2323, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_10 :
    m5b_33b_odBoxOk 3
      ⟨2323, 2331, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_11 :
    m5b_33b_odBoxOk 3
      ⟨2331, 2339, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_12 :
    m5b_33b_odBoxOk 3
      ⟨2339, 2347, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_13 :
    m5b_33b_odBoxOk 3
      ⟨2347, 2355, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_14 :
    m5b_33b_odBoxOk 3
      ⟨2355, 2363, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_15 :
    m5b_33b_odBoxOk 3
      ⟨2363, 2371, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_16 :
    m5b_33b_odBoxOk 3
      ⟨2371, 2379, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_17 :
    m5b_33b_odBoxOk 3
      ⟨2379, 2387, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_18 :
    m5b_33b_odBoxOk 3
      ⟨2387, 2395, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_19 :
    m5b_33b_odBoxOk 3
      ⟨2395, 2403, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_20 :
    m5b_33b_odBoxOk 3
      ⟨2403, 2411, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_21 :
    m5b_33b_odBoxOk 3
      ⟨2411, 2427, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_22 :
    m5b_33b_odBoxOk 3
      ⟨2427, 2443, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_23 :
    m5b_33b_odBoxOk 3
      ⟨2443, 2459, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_24 :
    m5b_33b_odBoxOk 3
      ⟨2459, 2475, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_25 :
    m5b_33b_odBoxOk 3
      ⟨2475, 2491, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_26 :
    m5b_33b_odBoxOk 3
      ⟨2491, 2507, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_27 :
    m5b_33b_odBoxOk 3
      ⟨2507, 2523, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_28 :
    m5b_33b_odBoxOk 3
      ⟨2523, 2539, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od3_g0_29 :
    m5b_33b_odBoxOk 3
      ⟨2539, 2555, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_33b_od3_g0_boxes : List OddFastBox :=
  [⟨2155, 2187, 512, 44, 13, 4, true⟩, ⟨2187, 2203, 512, 44, 11, 1, true⟩,
   ⟨2203, 2219, 512, 44, 11, 1, true⟩, ⟨2219, 2235, 512, 44, 11, 1, true⟩,
   ⟨2235, 2251, 512, 44, 11, 1, true⟩, ⟨2251, 2267, 512, 44, 12, 1, true⟩,
   ⟨2267, 2283, 512, 44, 12, 1, true⟩, ⟨2283, 2299, 512, 44, 12, 1, true⟩,
   ⟨2299, 2315, 512, 44, 13, 1, true⟩, ⟨2315, 2323, 512, 44, 12, 1, false⟩,
   ⟨2323, 2331, 512, 44, 12, 1, false⟩, ⟨2331, 2339, 512, 44, 12, 1, false⟩,
   ⟨2339, 2347, 512, 44, 12, 1, false⟩, ⟨2347, 2355, 512, 44, 12, 1, false⟩,
   ⟨2355, 2363, 512, 44, 12, 1, false⟩, ⟨2363, 2371, 512, 44, 12, 1, false⟩,
   ⟨2371, 2379, 512, 44, 12, 1, false⟩, ⟨2379, 2387, 512, 44, 12, 1, false⟩,
   ⟨2387, 2395, 512, 44, 12, 1, false⟩, ⟨2395, 2403, 512, 44, 12, 1, false⟩,
   ⟨2403, 2411, 512, 44, 11, 1, false⟩, ⟨2411, 2427, 512, 44, 14, 1, false⟩,
   ⟨2427, 2443, 512, 44, 13, 1, false⟩, ⟨2443, 2459, 512, 44, 12, 1, false⟩,
   ⟨2459, 2475, 512, 44, 11, 1, false⟩, ⟨2475, 2491, 512, 44, 11, 1, false⟩,
   ⟨2491, 2507, 512, 44, 11, 1, false⟩, ⟨2507, 2523, 512, 44, 11, 1, false⟩,
   ⟨2523, 2539, 512, 44, 10, 1, false⟩, ⟨2539, 2555, 512, 44, 10, 1, false⟩]
private theorem m5b_33b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_33b_pPos m5b_33b_pNeg m5b_33b_pPosCol m5b_33b_pNegCol
      1021 1024 2635 2640 2000 3 48 1 2555 512 2155 512 m5b_33b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od3_g0_29 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_33b_od3_g0 :
    OnRect 1021 1024 2635 2640 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_33b_alpha 48 1 3
        2155 512 2555 512) :=
  m5b_33b_gOddSeg 3 2155 512 (by decide) 2555 512 (by decide)
    m5b_33b_od3_g0_boxes rfl m5b_33b_od3_g0_ok

private theorem m5b_33b_od4_g0_0 :
    m5b_33b_odBoxOk 4
      ⟨6075, 6111, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od4_g0_1 :
    m5b_33b_odBoxOk 4
      ⟨6111, 6129, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od4_g0_2 :
    m5b_33b_odBoxOk 4
      ⟨6129, 6147, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od4_g0_3 :
    m5b_33b_odBoxOk 4
      ⟨6147, 6165, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od4_g0_4 :
    m5b_33b_odBoxOk 4
      ⟨6165, 6183, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od4_g0_5 :
    m5b_33b_odBoxOk 4
      ⟨6183, 6201, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od4_g0_6 :
    m5b_33b_odBoxOk 4
      ⟨6201, 6219, 1024, 42, 16, 2, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od4_g0_7 :
    m5b_33b_odBoxOk 4
      ⟨6219, 6237, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od4_g0_8 :
    m5b_33b_odBoxOk 4
      ⟨6237, 6255, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od4_g0_9 :
    m5b_33b_odBoxOk 4
      ⟨6255, 6273, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od4_g0_10 :
    m5b_33b_odBoxOk 4
      ⟨6273, 6291, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od4_g0_11 :
    m5b_33b_odBoxOk 4
      ⟨6291, 6327, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od4_g0_12 :
    m5b_33b_odBoxOk 4
      ⟨6327, 6363, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m5b_33b_od4_g0_boxes : List OddFastBox :=
  [⟨6075, 6111, 1024, 43, 12, 1, false⟩, ⟨6111, 6129, 1024, 43, 11, 1, false⟩,
   ⟨6129, 6147, 1024, 43, 11, 1, false⟩, ⟨6147, 6165, 1024, 42, 12, 1, false⟩,
   ⟨6165, 6183, 1024, 42, 13, 1, false⟩, ⟨6183, 6201, 1024, 42, 14, 1, false⟩,
   ⟨6201, 6219, 1024, 42, 16, 2, false⟩, ⟨6219, 6237, 1024, 42, 14, 1, false⟩,
   ⟨6237, 6255, 1024, 42, 13, 1, false⟩, ⟨6255, 6273, 1024, 42, 12, 1, false⟩,
   ⟨6273, 6291, 1024, 42, 11, 1, false⟩, ⟨6291, 6327, 1024, 42, 12, 1, false⟩,
   ⟨6327, 6363, 1024, 42, 11, 1, false⟩]
private theorem m5b_33b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_33b_pPos m5b_33b_pNeg m5b_33b_pPosCol m5b_33b_pNegCol
      1021 1024 2635 2640 2000 4 48 1 6363 1024 6075 1024 m5b_33b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od4_g0_12 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_33b_od4_g0 :
    OnRect 1021 1024 2635 2640 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_33b_alpha 48 1 4
        6075 1024 6363 1024) :=
  m5b_33b_gOddSeg 4 6075 1024 (by decide) 6363 1024 (by decide)
    m5b_33b_od4_g0_boxes rfl m5b_33b_od4_g0_ok

private theorem m5b_33b_od5_g0_0 :
    m5b_33b_odBoxOk 5
      ⟨7040, 7067, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od5_g0_1 :
    m5b_33b_odBoxOk 5
      ⟨7067, 7094, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od5_g0_2 :
    m5b_33b_odBoxOk 5
      ⟨7094, 7121, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od5_g0_3 :
    m5b_33b_odBoxOk 5
      ⟨7121, 7148, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od5_g0_4 :
    m5b_33b_odBoxOk 5
      ⟨7148, 7175, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od5_g0_5 :
    m5b_33b_odBoxOk 5
      ⟨7175, 7202, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od5_g0_6 :
    m5b_33b_odBoxOk 5
      ⟨7202, 7229, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od5_g0_7 :
    m5b_33b_odBoxOk 5
      ⟨7229, 7256, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od5_g0_8 :
    m5b_33b_odBoxOk 5
      ⟨7256, 7283, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od5_g0_9 :
    m5b_33b_odBoxOk 5
      ⟨7283, 7310, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od5_g0_10 :
    m5b_33b_odBoxOk 5
      ⟨7310, 7337, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od5_g0_11 :
    m5b_33b_odBoxOk 5
      ⟨7337, 7364, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od5_g0_12 :
    m5b_33b_odBoxOk 5
      ⟨7364, 7391, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od5_g0_13 :
    m5b_33b_odBoxOk 5
      ⟨7391, 7418, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od5_g0_14 :
    m5b_33b_odBoxOk 5
      ⟨7418, 7445, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od5_g0_15 :
    m5b_33b_odBoxOk 5
      ⟨7445, 7472, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_33b_od5_g0_boxes : List OddFastBox :=
  [⟨7040, 7067, 1024, 42, 11, 1, false⟩, ⟨7067, 7094, 1024, 42, 11, 1, false⟩,
   ⟨7094, 7121, 1024, 42, 11, 1, false⟩, ⟨7121, 7148, 1024, 42, 11, 1, false⟩,
   ⟨7148, 7175, 1024, 42, 11, 1, false⟩, ⟨7175, 7202, 1024, 41, 12, 1, false⟩,
   ⟨7202, 7229, 1024, 41, 12, 1, false⟩, ⟨7229, 7256, 1024, 41, 12, 1, false⟩,
   ⟨7256, 7283, 1024, 41, 12, 1, false⟩, ⟨7283, 7310, 1024, 41, 12, 1, false⟩,
   ⟨7310, 7337, 1024, 41, 11, 1, false⟩, ⟨7337, 7364, 1024, 41, 11, 1, false⟩,
   ⟨7364, 7391, 1024, 41, 11, 1, false⟩, ⟨7391, 7418, 1024, 41, 11, 1, false⟩,
   ⟨7418, 7445, 1024, 41, 10, 1, false⟩, ⟨7445, 7472, 1024, 41, 10, 1, false⟩]
private theorem m5b_33b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_33b_pPos m5b_33b_pNeg m5b_33b_pPosCol m5b_33b_pNegCol
      1021 1024 2635 2640 2000 5 48 1 7472 1024 7040 1024 m5b_33b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od5_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_33b_od5_g0 :
    OnRect 1021 1024 2635 2640 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_33b_alpha 48 1 5
        7040 1024 7472 1024) :=
  m5b_33b_gOddSeg 5 7040 1024 (by decide) 7472 1024 (by decide)
    m5b_33b_od5_g0_boxes rfl m5b_33b_od5_g0_ok

private theorem m5b_33b_od6_g0_0 :
    m5b_33b_odBoxOk 6
      ⟨7631, 7671, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od6_g0_1 :
    m5b_33b_odBoxOk 6
      ⟨7671, 7711, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od6_g0_2 :
    m5b_33b_odBoxOk 6
      ⟨7711, 7731, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od6_g0_3 :
    m5b_33b_odBoxOk 6
      ⟨7731, 7751, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od6_g0_4 :
    m5b_33b_odBoxOk 6
      ⟨7751, 7771, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od6_g0_5 :
    m5b_33b_odBoxOk 6
      ⟨7771, 7791, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_33b_od6_g0_boxes : List OddFastBox :=
  [⟨7631, 7671, 1024, 41, 12, 1, true⟩, ⟨7671, 7711, 1024, 41, 12, 1, true⟩,
   ⟨7711, 7731, 1024, 41, 11, 1, false⟩, ⟨7731, 7751, 1024, 41, 10, 1, false⟩,
   ⟨7751, 7771, 1024, 41, 10, 1, false⟩, ⟨7771, 7791, 1024, 41, 10, 1, false⟩]
private theorem m5b_33b_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_33b_pPos m5b_33b_pNeg m5b_33b_pPosCol m5b_33b_pNegCol
      1021 1024 2635 2640 2000 6 48 1 7791 1024 7631 1024 m5b_33b_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_33b_od6_g0_5 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_33b_od6_g0 :
    OnRect 1021 1024 2635 2640 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_33b_alpha 48 1 6
        7631 1024 7791 1024) :=
  m5b_33b_gOddSeg 6 7631 1024 (by decide) 7791 1024 (by decide)
    m5b_33b_od6_g0_boxes rfl m5b_33b_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
