/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba12bbCore

/-!
# Tile-level gap boxes for `m7ba_12bb` (windows the parent `pcp053` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7ba_12bb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7ba_12bb_m11 m7ba_12bb_m12 m7ba_12bb_m22
      m7ba_12bb_m11Col m7ba_12bb_m12Col m7ba_12bb_m22Col
      m7ba_12bb_hsI m7ba_12bb_hσI m7ba_12bb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 5230 5240 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7ba_12bb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7ba_12bb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7ba_12bb_m11 m7ba_12bb_m12 m7ba_12bb_m22
    m7ba_12bb_m11Col m7ba_12bb_m12Col m7ba_12bb_m22Col
    (by decide) (by decide) (by decide) m7ba_12bb_mat_ok
    m7ba_12bb_m11Col_ok m7ba_12bb_m12Col_ok m7ba_12bb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7ba_12bb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7ba_12bb_pPos m7ba_12bb_pNeg
      m7ba_12bb_pPosCol m7ba_12bb_pNegCol
      2057 2060 5230 5240 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 5230 5240 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_12bb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7ba_12bb_δ0I.Mem s35_scale
      (((5230 + 5240 - (2057 + 2060) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7ba_12bb_hδI.Mem s35_scale
      (((5240 - 5230 + (2060 - 2057) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7ba_12bb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7ba_12bb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7ba_12bb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7ba_12bb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7ba_12bb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7ba_12bb_psi_ok
    m7ba_12bb_pPosCol_ok m7ba_12bb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7ba_12bb_ev4_g0_0 :
    m7ba_12bb_evBoxOk 4
      ⟨5491, 5507, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_ev4_g0_1 :
    m7ba_12bb_evBoxOk 4
      ⟨5507, 5515, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_ev4_g0_2 :
    m7ba_12bb_evBoxOk 4
      ⟨5515, 5523, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_ev4_g0_3 :
    m7ba_12bb_evBoxOk 4
      ⟨5523, 5531, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_ev4_g0_4 :
    m7ba_12bb_evBoxOk 4
      ⟨5531, 5539, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_ev4_g0_5 :
    m7ba_12bb_evBoxOk 4
      ⟨5539, 5555, 1024, 22, 9, 2⟩ = true := by
  decide +kernel
private def m7ba_12bb_ev4_g0_boxes : List EvenFastBox :=
  [⟨5491, 5507, 1024, 22, 8, 1⟩, ⟨5507, 5515, 1024, 22, 6, 1⟩, ⟨5515, 5523, 1024, 22, 6, 1⟩,
   ⟨5523, 5531, 1024, 22, 6, 1⟩, ⟨5531, 5539, 1024, 22, 6, 1⟩, ⟨5539, 5555, 1024, 22, 9, 2⟩]
private theorem m7ba_12bb_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7ba_12bb_m11 m7ba_12bb_m12 m7ba_12bb_m22
      m7ba_12bb_m11Col m7ba_12bb_m12Col m7ba_12bb_m22Col
      m7ba_12bb_hsI m7ba_12bb_hσI m7ba_12bb_heI
      4 48 1 5555 1024 5491 1024 m7ba_12bb_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7ba_12bb_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_12bb_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_12bb_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_12bb_ev4_g0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_12bb_ev4_g0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_12bb_ev4_g0_5 <|
  checkEvenSegFast_nil (by decide)

private theorem m7ba_12bb_ev4_g0 :
    OnRect 2057 2060 5230 5240 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7ba_12bb_alpha 48 1 4
        5491 1024 5555 1024) :=
  m7ba_12bb_gEvenSeg 4 5491 1024 (by decide) 5555 1024 (by decide)
    m7ba_12bb_ev4_g0_boxes rfl m7ba_12bb_ev4_g0_ok

private theorem m7ba_12bb_od2_g0_0 :
    m7ba_12bb_odBoxOk 2
      ⟨3331, 3395, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_1 :
    m7ba_12bb_odBoxOk 2
      ⟨3395, 3459, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_2 :
    m7ba_12bb_odBoxOk 2
      ⟨3459, 3523, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_3 :
    m7ba_12bb_odBoxOk 2
      ⟨3523, 3587, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_4 :
    m7ba_12bb_odBoxOk 2
      ⟨3587, 3619, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_5 :
    m7ba_12bb_odBoxOk 2
      ⟨3619, 3651, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_6 :
    m7ba_12bb_odBoxOk 2
      ⟨3651, 3683, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_7 :
    m7ba_12bb_odBoxOk 2
      ⟨3683, 3715, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_8 :
    m7ba_12bb_odBoxOk 2
      ⟨3715, 3747, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_9 :
    m7ba_12bb_odBoxOk 2
      ⟨3747, 3779, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_10 :
    m7ba_12bb_odBoxOk 2
      ⟨3779, 3811, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_11 :
    m7ba_12bb_odBoxOk 2
      ⟨3811, 3843, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_12 :
    m7ba_12bb_odBoxOk 2
      ⟨3843, 3875, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_13 :
    m7ba_12bb_odBoxOk 2
      ⟨3875, 3907, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_14 :
    m7ba_12bb_odBoxOk 2
      ⟨3907, 3939, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_15 :
    m7ba_12bb_odBoxOk 2
      ⟨3939, 3971, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_16 :
    m7ba_12bb_odBoxOk 2
      ⟨3971, 4003, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_17 :
    m7ba_12bb_odBoxOk 2
      ⟨4003, 4035, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_18 :
    m7ba_12bb_odBoxOk 2
      ⟨4035, 4067, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_19 :
    m7ba_12bb_odBoxOk 2
      ⟨4067, 4099, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_20 :
    m7ba_12bb_odBoxOk 2
      ⟨4099, 4131, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_21 :
    m7ba_12bb_odBoxOk 2
      ⟨4131, 4163, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_22 :
    m7ba_12bb_odBoxOk 2
      ⟨4163, 4195, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_23 :
    m7ba_12bb_odBoxOk 2
      ⟨4195, 4227, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_24 :
    m7ba_12bb_odBoxOk 2
      ⟨4227, 4259, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_25 :
    m7ba_12bb_odBoxOk 2
      ⟨4259, 4291, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_26 :
    m7ba_12bb_odBoxOk 2
      ⟨4291, 4323, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_27 :
    m7ba_12bb_odBoxOk 2
      ⟨4323, 4355, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_28 :
    m7ba_12bb_odBoxOk 2
      ⟨4355, 4387, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_29 :
    m7ba_12bb_odBoxOk 2
      ⟨4387, 4419, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_30 :
    m7ba_12bb_odBoxOk 2
      ⟨4419, 4451, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_31 :
    m7ba_12bb_odBoxOk 2
      ⟨4451, 4483, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_32 :
    m7ba_12bb_odBoxOk 2
      ⟨4483, 4515, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_33 :
    m7ba_12bb_odBoxOk 2
      ⟨4515, 4547, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_34 :
    m7ba_12bb_odBoxOk 2
      ⟨4547, 4579, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_35 :
    m7ba_12bb_odBoxOk 2
      ⟨4579, 4611, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_36 :
    m7ba_12bb_odBoxOk 2
      ⟨4611, 4643, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_37 :
    m7ba_12bb_odBoxOk 2
      ⟨4643, 4675, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_38 :
    m7ba_12bb_odBoxOk 2
      ⟨4675, 4707, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_39 :
    m7ba_12bb_odBoxOk 2
      ⟨4707, 4739, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_40 :
    m7ba_12bb_odBoxOk 2
      ⟨4739, 4771, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_41 :
    m7ba_12bb_odBoxOk 2
      ⟨4771, 4803, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_42 :
    m7ba_12bb_odBoxOk 2
      ⟨4803, 4835, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_43 :
    m7ba_12bb_odBoxOk 2
      ⟨4835, 4867, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_44 :
    m7ba_12bb_odBoxOk 2
      ⟨4867, 4899, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_45 :
    m7ba_12bb_odBoxOk 2
      ⟨4899, 4931, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_46 :
    m7ba_12bb_odBoxOk 2
      ⟨4931, 4963, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_47 :
    m7ba_12bb_odBoxOk 2
      ⟨4963, 4995, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_48 :
    m7ba_12bb_odBoxOk 2
      ⟨4995, 5027, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_49 :
    m7ba_12bb_odBoxOk 2
      ⟨5027, 5059, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_50 :
    m7ba_12bb_odBoxOk 2
      ⟨5059, 5123, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_51 :
    m7ba_12bb_odBoxOk 2
      ⟨5123, 5163, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od2_g0_52 :
    m7ba_12bb_odBoxOk 2
      ⟨5163, 5203, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private def m7ba_12bb_od2_g0_boxes : List OddFastBox :=
  [⟨3331, 3395, 1024, 45, 11, 1, true⟩, ⟨3395, 3459, 1024, 45, 12, 1, true⟩,
   ⟨3459, 3523, 1024, 45, 12, 1, true⟩, ⟨3523, 3587, 1024, 45, 13, 1, true⟩,
   ⟨3587, 3619, 1024, 45, 11, 1, false⟩, ⟨3619, 3651, 1024, 45, 11, 1, false⟩,
   ⟨3651, 3683, 1024, 45, 11, 1, false⟩, ⟨3683, 3715, 1024, 45, 11, 1, false⟩,
   ⟨3715, 3747, 1024, 45, 11, 1, false⟩, ⟨3747, 3779, 1024, 45, 11, 1, false⟩,
   ⟨3779, 3811, 1024, 45, 11, 1, false⟩, ⟨3811, 3843, 1024, 45, 10, 1, false⟩,
   ⟨3843, 3875, 1024, 45, 10, 1, false⟩, ⟨3875, 3907, 1024, 45, 10, 1, false⟩,
   ⟨3907, 3939, 1024, 45, 10, 1, false⟩, ⟨3939, 3971, 1024, 45, 10, 1, false⟩,
   ⟨3971, 4003, 1024, 45, 10, 1, false⟩, ⟨4003, 4035, 1024, 45, 11, 1, false⟩,
   ⟨4035, 4067, 1024, 45, 11, 1, false⟩, ⟨4067, 4099, 1024, 45, 11, 1, false⟩,
   ⟨4099, 4131, 1024, 44, 11, 1, false⟩, ⟨4131, 4163, 1024, 44, 11, 1, false⟩,
   ⟨4163, 4195, 1024, 44, 11, 1, false⟩, ⟨4195, 4227, 1024, 44, 11, 1, false⟩,
   ⟨4227, 4259, 1024, 44, 11, 1, false⟩, ⟨4259, 4291, 1024, 44, 11, 1, false⟩,
   ⟨4291, 4323, 1024, 44, 11, 1, false⟩, ⟨4323, 4355, 1024, 44, 11, 1, false⟩,
   ⟨4355, 4387, 1024, 44, 11, 1, false⟩, ⟨4387, 4419, 1024, 44, 11, 1, false⟩,
   ⟨4419, 4451, 1024, 44, 11, 1, false⟩, ⟨4451, 4483, 1024, 44, 11, 1, false⟩,
   ⟨4483, 4515, 1024, 44, 11, 1, false⟩, ⟨4515, 4547, 1024, 44, 11, 1, false⟩,
   ⟨4547, 4579, 1024, 44, 11, 1, false⟩, ⟨4579, 4611, 1024, 44, 11, 1, false⟩,
   ⟨4611, 4643, 1024, 44, 11, 1, false⟩, ⟨4643, 4675, 1024, 44, 11, 1, false⟩,
   ⟨4675, 4707, 1024, 44, 11, 1, false⟩, ⟨4707, 4739, 1024, 44, 11, 1, false⟩,
   ⟨4739, 4771, 1024, 44, 11, 1, false⟩, ⟨4771, 4803, 1024, 44, 11, 1, false⟩,
   ⟨4803, 4835, 1024, 44, 11, 1, false⟩, ⟨4835, 4867, 1024, 44, 10, 1, false⟩,
   ⟨4867, 4899, 1024, 44, 10, 1, false⟩, ⟨4899, 4931, 1024, 44, 10, 1, false⟩,
   ⟨4931, 4963, 1024, 44, 10, 1, false⟩, ⟨4963, 4995, 1024, 44, 10, 1, false⟩,
   ⟨4995, 5027, 1024, 44, 10, 1, false⟩, ⟨5027, 5059, 1024, 44, 9, 1, false⟩,
   ⟨5059, 5123, 1024, 44, 13, 1, false⟩, ⟨5123, 5163, 1024, 43, 9, 1, false⟩,
   ⟨5163, 5203, 1024, 43, 9, 1, false⟩]
private theorem m7ba_12bb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_12bb_pPos m7ba_12bb_pNeg m7ba_12bb_pPosCol m7ba_12bb_pNegCol
      2057 2060 5230 5240 4000 2 48 1 5203 1024 3331 1024 m7ba_12bb_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od2_g0_52 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_12bb_od2_g0 :
    OnRect 2057 2060 5230 5240 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_12bb_alpha 48 1 2
        3331 1024 5203 1024) :=
  m7ba_12bb_gOddSeg 2 3331 1024 (by decide) 5203 1024 (by decide)
    m7ba_12bb_od2_g0_boxes rfl m7ba_12bb_od2_g0_ok

private theorem m7ba_12bb_od3_g0_0 :
    m7ba_12bb_odBoxOk 3
      ⟨64, 65, 16, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_1 :
    m7ba_12bb_odBoxOk 3
      ⟨130, 131, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_2 :
    m7ba_12bb_odBoxOk 3
      ⟨131, 132, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_3 :
    m7ba_12bb_odBoxOk 3
      ⟨132, 133, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_4 :
    m7ba_12bb_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_5 :
    m7ba_12bb_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_6 :
    m7ba_12bb_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_7 :
    m7ba_12bb_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_8 :
    m7ba_12bb_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_9 :
    m7ba_12bb_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_10 :
    m7ba_12bb_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_11 :
    m7ba_12bb_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_12 :
    m7ba_12bb_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_13 :
    m7ba_12bb_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_14 :
    m7ba_12bb_odBoxOk 3
      ⟨143, 144, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_15 :
    m7ba_12bb_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_16 :
    m7ba_12bb_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_17 :
    m7ba_12bb_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_18 :
    m7ba_12bb_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_19 :
    m7ba_12bb_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_20 :
    m7ba_12bb_odBoxOk 3
      ⟨293, 295, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_21 :
    m7ba_12bb_odBoxOk 3
      ⟨295, 297, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_22 :
    m7ba_12bb_odBoxOk 3
      ⟨297, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_23 :
    m7ba_12bb_odBoxOk 3
      ⟨299, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_24 :
    m7ba_12bb_odBoxOk 3
      ⟨301, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_25 :
    m7ba_12bb_odBoxOk 3
      ⟨303, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_26 :
    m7ba_12bb_odBoxOk 3
      ⟨305, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_27 :
    m7ba_12bb_odBoxOk 3
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_28 :
    m7ba_12bb_odBoxOk 3
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_29 :
    m7ba_12bb_odBoxOk 3
      ⟨311, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_30 :
    m7ba_12bb_odBoxOk 3
      ⟨313, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_31 :
    m7ba_12bb_odBoxOk 3
      ⟨315, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_32 :
    m7ba_12bb_odBoxOk 3
      ⟨317, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_33 :
    m7ba_12bb_odBoxOk 3
      ⟨319, 321, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_34 :
    m7ba_12bb_odBoxOk 3
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_35 :
    m7ba_12bb_odBoxOk 3
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_36 :
    m7ba_12bb_odBoxOk 3
      ⟨325, 327, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_37 :
    m7ba_12bb_odBoxOk 3
      ⟨327, 329, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_38 :
    m7ba_12bb_odBoxOk 3
      ⟨329, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_39 :
    m7ba_12bb_odBoxOk 3
      ⟨331, 333, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_40 :
    m7ba_12bb_odBoxOk 3
      ⟨333, 337, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od3_g0_41 :
    m7ba_12bb_odBoxOk 3
      ⟨337, 340, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m7ba_12bb_od3_g0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 13, 4, true⟩, ⟨130, 131, 32, 44, 11, 1, true⟩,
   ⟨131, 132, 32, 44, 11, 1, true⟩, ⟨132, 133, 32, 44, 11, 1, true⟩,
   ⟨133, 134, 32, 44, 12, 1, true⟩, ⟨134, 135, 32, 44, 12, 1, true⟩,
   ⟨135, 136, 32, 44, 12, 1, true⟩, ⟨136, 137, 32, 44, 12, 1, true⟩,
   ⟨137, 138, 32, 44, 12, 1, true⟩, ⟨138, 139, 32, 44, 12, 1, true⟩,
   ⟨139, 140, 32, 44, 12, 1, true⟩, ⟨140, 141, 32, 44, 12, 1, true⟩,
   ⟨141, 142, 32, 44, 13, 1, true⟩, ⟨142, 143, 32, 44, 13, 1, true⟩,
   ⟨143, 144, 32, 44, 13, 1, true⟩, ⟨288, 289, 64, 44, 12, 1, false⟩,
   ⟨289, 290, 64, 44, 12, 1, false⟩, ⟨290, 291, 64, 44, 12, 1, false⟩,
   ⟨291, 292, 64, 44, 12, 1, false⟩, ⟨292, 293, 64, 44, 12, 1, false⟩,
   ⟨293, 295, 64, 44, 15, 1, false⟩, ⟨295, 297, 64, 44, 14, 1, false⟩,
   ⟨297, 299, 64, 44, 13, 1, false⟩, ⟨299, 301, 64, 44, 13, 1, false⟩,
   ⟨301, 303, 64, 44, 13, 1, false⟩, ⟨303, 305, 64, 44, 13, 1, false⟩,
   ⟨305, 307, 64, 44, 12, 1, false⟩, ⟨307, 309, 64, 44, 12, 1, false⟩,
   ⟨309, 311, 64, 44, 12, 1, false⟩, ⟨311, 313, 64, 44, 12, 1, false⟩,
   ⟨313, 315, 64, 44, 12, 1, false⟩, ⟨315, 317, 64, 44, 12, 1, false⟩,
   ⟨317, 319, 64, 44, 11, 1, false⟩, ⟨319, 321, 64, 44, 11, 1, false⟩,
   ⟨321, 323, 64, 43, 11, 1, false⟩, ⟨323, 325, 64, 43, 11, 1, false⟩,
   ⟨325, 327, 64, 43, 10, 1, false⟩, ⟨327, 329, 64, 43, 10, 1, false⟩,
   ⟨329, 331, 64, 43, 10, 1, false⟩, ⟨331, 333, 64, 43, 10, 1, false⟩,
   ⟨333, 337, 64, 43, 13, 1, false⟩, ⟨337, 340, 64, 43, 10, 1, false⟩]
private theorem m7ba_12bb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_12bb_pPos m7ba_12bb_pNeg m7ba_12bb_pPosCol m7ba_12bb_pNegCol
      2057 2060 5230 5240 4000 3 48 1 340 64 64 16 m7ba_12bb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od3_g0_41 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_12bb_od3_g0 :
    OnRect 2057 2060 5230 5240 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_12bb_alpha 48 1 3
        64 16 340 64) :=
  m7ba_12bb_gOddSeg 3 64 16 (by decide) 340 64 (by decide)
    m7ba_12bb_od3_g0_boxes rfl m7ba_12bb_od3_g0_ok

private theorem m7ba_12bb_od4_g0_0 :
    m7ba_12bb_odBoxOk 4
      ⟨6045, 6087, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_1 :
    m7ba_12bb_odBoxOk 4
      ⟨6087, 6108, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_2 :
    m7ba_12bb_odBoxOk 4
      ⟨6108, 6129, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_3 :
    m7ba_12bb_odBoxOk 4
      ⟨6129, 6150, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_4 :
    m7ba_12bb_odBoxOk 4
      ⟨6150, 6171, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_5 :
    m7ba_12bb_odBoxOk 4
      ⟨12342, 12363, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_6 :
    m7ba_12bb_odBoxOk 4
      ⟨12363, 12384, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_7 :
    m7ba_12bb_odBoxOk 4
      ⟨24768, 24789, 4096, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_8 :
    m7ba_12bb_odBoxOk 4
      ⟨24789, 24810, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_9 :
    m7ba_12bb_odBoxOk 4
      ⟨24810, 24831, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_10 :
    m7ba_12bb_odBoxOk 4
      ⟨49662, 49683, 8192, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_11 :
    m7ba_12bb_odBoxOk 4
      ⟨49683, 49704, 8192, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_12 :
    m7ba_12bb_odBoxOk 4
      ⟨49704, 49725, 8192, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_13 :
    m7ba_12bb_odBoxOk 4
      ⟨49725, 49746, 8192, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_14 :
    m7ba_12bb_odBoxOk 4
      ⟨24873, 24894, 4096, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_15 :
    m7ba_12bb_odBoxOk 4
      ⟨24894, 24915, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_16 :
    m7ba_12bb_odBoxOk 4
      ⟨24915, 24957, 4096, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_17 :
    m7ba_12bb_odBoxOk 4
      ⟨24957, 24999, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_18 :
    m7ba_12bb_odBoxOk 4
      ⟨24999, 25041, 4096, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_19 :
    m7ba_12bb_odBoxOk 4
      ⟨25041, 25125, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_20 :
    m7ba_12bb_odBoxOk 4
      ⟨25125, 25209, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_21 :
    m7ba_12bb_odBoxOk 4
      ⟨25209, 25293, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_22 :
    m7ba_12bb_odBoxOk 4
      ⟨25293, 25377, 4096, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od4_g0_23 :
    m7ba_12bb_odBoxOk 4
      ⟨25377, 25524, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m7ba_12bb_od4_g0_boxes : List OddFastBox :=
  [⟨6045, 6087, 1024, 43, 12, 1, false⟩, ⟨6087, 6108, 1024, 43, 10, 1, false⟩,
   ⟨6108, 6129, 1024, 43, 11, 1, false⟩, ⟨6129, 6150, 1024, 43, 12, 1, false⟩,
   ⟨6150, 6171, 1024, 42, 14, 1, false⟩, ⟨12342, 12363, 2048, 42, 12, 1, false⟩,
   ⟨12363, 12384, 2048, 42, 13, 1, false⟩, ⟨24768, 24789, 4096, 48, 13, 1, false⟩,
   ⟨24789, 24810, 4096, 48, 14, 1, false⟩, ⟨24810, 24831, 4096, 48, 15, 1, false⟩,
   ⟨49662, 49683, 8192, 48, 15, 1, false⟩, ⟨49683, 49704, 8192, 48, 16, 1, false⟩,
   ⟨49704, 49725, 8192, 48, 16, 1, false⟩, ⟨49725, 49746, 8192, 48, 16, 1, false⟩,
   ⟨24873, 24894, 4096, 48, 17, 1, false⟩, ⟨24894, 24915, 4096, 48, 14, 1, false⟩,
   ⟨24915, 24957, 4096, 42, 16, 1, false⟩, ⟨24957, 24999, 4096, 42, 13, 1, false⟩,
   ⟨24999, 25041, 4096, 42, 12, 1, false⟩, ⟨25041, 25125, 4096, 42, 13, 1, false⟩,
   ⟨25125, 25209, 4096, 42, 11, 1, false⟩, ⟨25209, 25293, 4096, 42, 11, 1, false⟩,
   ⟨25293, 25377, 4096, 42, 10, 1, false⟩, ⟨25377, 25524, 4096, 42, 11, 1, false⟩]
private theorem m7ba_12bb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_12bb_pPos m7ba_12bb_pNeg m7ba_12bb_pPosCol m7ba_12bb_pNegCol
      2057 2060 5230 5240 4000 4 48 1 25524 4096 6045 1024 m7ba_12bb_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od4_g0_23 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_12bb_od4_g0 :
    OnRect 2057 2060 5230 5240 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_12bb_alpha 48 1 4
        6045 1024 25524 4096) :=
  m7ba_12bb_gOddSeg 4 6045 1024 (by decide) 25524 4096 (by decide)
    m7ba_12bb_od4_g0_boxes rfl m7ba_12bb_od4_g0_ok

private theorem m7ba_12bb_od5_g0_0 :
    m7ba_12bb_odBoxOk 5
      ⟨6497, 6529, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_1 :
    m7ba_12bb_odBoxOk 5
      ⟨6529, 6561, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_2 :
    m7ba_12bb_odBoxOk 5
      ⟨6561, 6593, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_3 :
    m7ba_12bb_odBoxOk 5
      ⟨6593, 6625, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_4 :
    m7ba_12bb_odBoxOk 5
      ⟨6625, 6657, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_5 :
    m7ba_12bb_odBoxOk 5
      ⟨6657, 6689, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_6 :
    m7ba_12bb_odBoxOk 5
      ⟨6689, 6721, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_7 :
    m7ba_12bb_odBoxOk 5
      ⟨6721, 6753, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_8 :
    m7ba_12bb_odBoxOk 5
      ⟨6753, 6785, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_9 :
    m7ba_12bb_odBoxOk 5
      ⟨6785, 6817, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_10 :
    m7ba_12bb_odBoxOk 5
      ⟨6817, 6849, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_11 :
    m7ba_12bb_odBoxOk 5
      ⟨6849, 6881, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_12 :
    m7ba_12bb_odBoxOk 5
      ⟨6881, 6913, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_13 :
    m7ba_12bb_odBoxOk 5
      ⟨6913, 6945, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_14 :
    m7ba_12bb_odBoxOk 5
      ⟨6945, 6977, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_15 :
    m7ba_12bb_odBoxOk 5
      ⟨6977, 7009, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_16 :
    m7ba_12bb_odBoxOk 5
      ⟨7009, 7041, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_17 :
    m7ba_12bb_odBoxOk 5
      ⟨7041, 7073, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_18 :
    m7ba_12bb_odBoxOk 5
      ⟨7073, 7105, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_19 :
    m7ba_12bb_odBoxOk 5
      ⟨7105, 7137, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_20 :
    m7ba_12bb_odBoxOk 5
      ⟨7137, 7169, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_21 :
    m7ba_12bb_odBoxOk 5
      ⟨7169, 7201, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_22 :
    m7ba_12bb_odBoxOk 5
      ⟨7201, 7233, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_23 :
    m7ba_12bb_odBoxOk 5
      ⟨7233, 7265, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_24 :
    m7ba_12bb_odBoxOk 5
      ⟨7265, 7297, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_25 :
    m7ba_12bb_odBoxOk 5
      ⟨7297, 7329, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_26 :
    m7ba_12bb_odBoxOk 5
      ⟨7329, 7361, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_27 :
    m7ba_12bb_odBoxOk 5
      ⟨7361, 7393, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_28 :
    m7ba_12bb_odBoxOk 5
      ⟨7393, 7425, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_29 :
    m7ba_12bb_odBoxOk 5
      ⟨7425, 7457, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_30 :
    m7ba_12bb_odBoxOk 5
      ⟨7457, 7481, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_12bb_od5_g0_31 :
    m7ba_12bb_odBoxOk 5
      ⟨7481, 7505, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m7ba_12bb_od5_g0_boxes : List OddFastBox :=
  [⟨6497, 6529, 1024, 42, 10, 1, true⟩, ⟨6529, 6561, 1024, 42, 11, 1, true⟩,
   ⟨6561, 6593, 1024, 42, 11, 1, true⟩, ⟨6593, 6625, 1024, 42, 11, 1, true⟩,
   ⟨6625, 6657, 1024, 42, 11, 1, true⟩, ⟨6657, 6689, 1024, 42, 12, 1, false⟩,
   ⟨6689, 6721, 1024, 42, 11, 1, false⟩, ⟨6721, 6753, 1024, 42, 11, 1, false⟩,
   ⟨6753, 6785, 1024, 42, 11, 1, false⟩, ⟨6785, 6817, 1024, 42, 11, 1, false⟩,
   ⟨6817, 6849, 1024, 42, 11, 1, false⟩, ⟨6849, 6881, 1024, 42, 11, 1, false⟩,
   ⟨6881, 6913, 1024, 42, 11, 1, false⟩, ⟨6913, 6945, 1024, 42, 11, 1, false⟩,
   ⟨6945, 6977, 1024, 42, 11, 1, false⟩, ⟨6977, 7009, 1024, 42, 11, 1, false⟩,
   ⟨7009, 7041, 1024, 42, 11, 1, false⟩, ⟨7041, 7073, 1024, 42, 11, 1, false⟩,
   ⟨7073, 7105, 1024, 42, 12, 1, false⟩, ⟨7105, 7137, 1024, 42, 12, 1, false⟩,
   ⟨7137, 7169, 1024, 42, 12, 1, false⟩, ⟨7169, 7201, 1024, 41, 12, 1, false⟩,
   ⟨7201, 7233, 1024, 41, 12, 1, false⟩, ⟨7233, 7265, 1024, 41, 12, 1, false⟩,
   ⟨7265, 7297, 1024, 41, 12, 1, false⟩, ⟨7297, 7329, 1024, 41, 12, 1, false⟩,
   ⟨7329, 7361, 1024, 41, 11, 1, false⟩, ⟨7361, 7393, 1024, 41, 11, 1, false⟩,
   ⟨7393, 7425, 1024, 41, 11, 1, false⟩, ⟨7425, 7457, 1024, 41, 10, 1, false⟩,
   ⟨7457, 7481, 1024, 41, 10, 1, false⟩, ⟨7481, 7505, 1024, 41, 10, 1, false⟩]
private theorem m7ba_12bb_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_12bb_pPos m7ba_12bb_pNeg m7ba_12bb_pPosCol m7ba_12bb_pNegCol
      2057 2060 5230 5240 4000 5 48 1 7505 1024 6497 1024 m7ba_12bb_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_12bb_od5_g0_31 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_12bb_od5_g0 :
    OnRect 2057 2060 5230 5240 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_12bb_alpha 48 1 5
        6497 1024 7505 1024) :=
  m7ba_12bb_gOddSeg 5 6497 1024 (by decide) 7505 1024 (by decide)
    m7ba_12bb_od5_g0_boxes rfl m7ba_12bb_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
