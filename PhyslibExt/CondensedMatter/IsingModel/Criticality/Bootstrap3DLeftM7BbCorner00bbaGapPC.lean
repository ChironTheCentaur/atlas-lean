/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00bbaCore

/-!
# Tile-level gap boxes for `m7bbco_00bba` (windows the parent `pcp102` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7bbco_00bba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7bbco_00bba_m11 m7bbco_00bba_m12 m7bbco_00bba_m22
      m7bbco_00bba_m11Col m7bbco_00bba_m12Col m7bbco_00bba_m22Col
      m7bbco_00bba_hsI m7bbco_00bba_hσI m7bbco_00bba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 8228 8240 21690 21705 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7bbco_00bba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bbco_00bba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7bbco_00bba_m11 m7bbco_00bba_m12 m7bbco_00bba_m22
    m7bbco_00bba_m11Col m7bbco_00bba_m12Col m7bbco_00bba_m22Col
    (by decide) (by decide) (by decide) m7bbco_00bba_mat_ok
    m7bbco_00bba_m11Col_ok m7bbco_00bba_m12Col_ok m7bbco_00bba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7bbco_00bba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7bbco_00bba_pPos m7bbco_00bba_pNeg
      m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 8228 8240 21690 21705 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbco_00bba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7bbco_00bba_δ0I.Mem s35_scale
      (((21690 + 21705 - (8228 + 8240) : ℤ) : ℝ) / ((2 * 16000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7bbco_00bba_hδI.Mem s35_scale
      (((21705 - 21690 + (8240 - 8228) : ℤ) : ℝ) / ((2 * 16000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bbco_00bba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bbco_00bba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7bbco_00bba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7bbco_00bba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bbco_00bba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7bbco_00bba_psi_ok
    m7bbco_00bba_pPosCol_ok m7bbco_00bba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7bbco_00bba_ev2_g0_0 :
    m7bbco_00bba_evBoxOk 2
      ⟨768, 769, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_ev2_g0_1 :
    m7bbco_00bba_evBoxOk 2
      ⟨769, 771, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_ev2_g0_2 :
    m7bbco_00bba_evBoxOk 2
      ⟨771, 772, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private def m7bbco_00bba_ev2_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 8, 1⟩, ⟨769, 771, 256, 23, 7, 1⟩, ⟨771, 772, 256, 27, 6, 1⟩]
private theorem m7bbco_00bba_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_m11 m7bbco_00bba_m12 m7bbco_00bba_m22
      m7bbco_00bba_m11Col m7bbco_00bba_m12Col m7bbco_00bba_m22Col
      m7bbco_00bba_hsI m7bbco_00bba_hσI m7bbco_00bba_heI
      2 48 1 772 256 768 256 m7bbco_00bba_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7bbco_00bba_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7bbco_00bba_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m7bbco_00bba_ev2_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m7bbco_00bba_ev2_g0 :
    OnRect 8228 8240 21690 21705 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7bbco_00bba_alpha 48 1 2
        768 256 772 256) :=
  m7bbco_00bba_gEvenSeg 2 768 256 (by decide) 772 256 (by decide)
    m7bbco_00bba_ev2_g0_boxes rfl m7bbco_00bba_ev2_g0_ok

private theorem m7bbco_00bba_ev6_g0_0 :
    m7bbco_00bba_evBoxOk 6
      ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_ev6_g0_1 :
    m7bbco_00bba_evBoxOk 6
      ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_ev6_g0_2 :
    m7bbco_00bba_evBoxOk 6
      ⟨1795, 1796, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private def m7bbco_00bba_ev6_g0_boxes : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 7, 1⟩, ⟨1793, 1795, 256, 21, 6, 1⟩, ⟨1795, 1796, 256, 25, 5, 1⟩]
private theorem m7bbco_00bba_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_m11 m7bbco_00bba_m12 m7bbco_00bba_m22
      m7bbco_00bba_m11Col m7bbco_00bba_m12Col m7bbco_00bba_m22Col
      m7bbco_00bba_hsI m7bbco_00bba_hσI m7bbco_00bba_heI
      6 48 1 1796 256 1792 256 m7bbco_00bba_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7bbco_00bba_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7bbco_00bba_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m7bbco_00bba_ev6_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m7bbco_00bba_ev6_g0 :
    OnRect 8228 8240 21690 21705 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7bbco_00bba_alpha 48 1 6
        1792 256 1796 256) :=
  m7bbco_00bba_gEvenSeg 6 1792 256 (by decide) 1796 256 (by decide)
    m7bbco_00bba_ev6_g0_boxes rfl m7bbco_00bba_ev6_g0_ok

private theorem m7bbco_00bba_od2_g0_0 :
    m7bbco_00bba_odBoxOk 2
      ⟨3585, 3601, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_1 :
    m7bbco_00bba_odBoxOk 2
      ⟨3601, 3617, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_2 :
    m7bbco_00bba_odBoxOk 2
      ⟨3617, 3633, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_3 :
    m7bbco_00bba_odBoxOk 2
      ⟨3633, 3649, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_4 :
    m7bbco_00bba_odBoxOk 2
      ⟨3649, 3665, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_5 :
    m7bbco_00bba_odBoxOk 2
      ⟨3665, 3681, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_6 :
    m7bbco_00bba_odBoxOk 2
      ⟨3681, 3697, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_7 :
    m7bbco_00bba_odBoxOk 2
      ⟨3697, 3713, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_8 :
    m7bbco_00bba_odBoxOk 2
      ⟨3713, 3729, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_9 :
    m7bbco_00bba_odBoxOk 2
      ⟨3729, 3745, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_10 :
    m7bbco_00bba_odBoxOk 2
      ⟨3745, 3761, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_11 :
    m7bbco_00bba_odBoxOk 2
      ⟨3761, 3777, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_12 :
    m7bbco_00bba_odBoxOk 2
      ⟨3777, 3793, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_13 :
    m7bbco_00bba_odBoxOk 2
      ⟨3793, 3809, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_14 :
    m7bbco_00bba_odBoxOk 2
      ⟨3809, 3825, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_15 :
    m7bbco_00bba_odBoxOk 2
      ⟨3825, 3841, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_16 :
    m7bbco_00bba_odBoxOk 2
      ⟨3841, 3857, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_17 :
    m7bbco_00bba_odBoxOk 2
      ⟨3857, 3873, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_18 :
    m7bbco_00bba_odBoxOk 2
      ⟨3873, 3889, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_19 :
    m7bbco_00bba_odBoxOk 2
      ⟨3889, 3905, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_20 :
    m7bbco_00bba_odBoxOk 2
      ⟨3905, 3921, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_21 :
    m7bbco_00bba_odBoxOk 2
      ⟨3921, 3937, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_22 :
    m7bbco_00bba_odBoxOk 2
      ⟨3937, 3953, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_23 :
    m7bbco_00bba_odBoxOk 2
      ⟨3953, 3969, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_24 :
    m7bbco_00bba_odBoxOk 2
      ⟨3969, 3985, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_25 :
    m7bbco_00bba_odBoxOk 2
      ⟨3985, 4001, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_26 :
    m7bbco_00bba_odBoxOk 2
      ⟨4001, 4017, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_27 :
    m7bbco_00bba_odBoxOk 2
      ⟨4017, 4033, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_28 :
    m7bbco_00bba_odBoxOk 2
      ⟨4033, 4049, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_29 :
    m7bbco_00bba_odBoxOk 2
      ⟨4049, 4065, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_30 :
    m7bbco_00bba_odBoxOk 2
      ⟨4065, 4081, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_31 :
    m7bbco_00bba_odBoxOk 2
      ⟨4081, 4097, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_32 :
    m7bbco_00bba_odBoxOk 2
      ⟨4097, 4113, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_33 :
    m7bbco_00bba_odBoxOk 2
      ⟨4113, 4129, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_34 :
    m7bbco_00bba_odBoxOk 2
      ⟨4129, 4145, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_35 :
    m7bbco_00bba_odBoxOk 2
      ⟨4145, 4161, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_36 :
    m7bbco_00bba_odBoxOk 2
      ⟨4161, 4177, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_37 :
    m7bbco_00bba_odBoxOk 2
      ⟨4177, 4193, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_38 :
    m7bbco_00bba_odBoxOk 2
      ⟨4193, 4209, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_39 :
    m7bbco_00bba_odBoxOk 2
      ⟨4209, 4225, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_40 :
    m7bbco_00bba_odBoxOk 2
      ⟨4225, 4241, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_41 :
    m7bbco_00bba_odBoxOk 2
      ⟨4241, 4257, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_42 :
    m7bbco_00bba_odBoxOk 2
      ⟨4257, 4265, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_43 :
    m7bbco_00bba_odBoxOk 2
      ⟨4265, 4273, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_44 :
    m7bbco_00bba_odBoxOk 2
      ⟨4273, 4281, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_45 :
    m7bbco_00bba_odBoxOk 2
      ⟨4281, 4289, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_46 :
    m7bbco_00bba_odBoxOk 2
      ⟨4289, 4297, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_47 :
    m7bbco_00bba_odBoxOk 2
      ⟨4297, 4305, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_48 :
    m7bbco_00bba_odBoxOk 2
      ⟨4305, 4313, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_49 :
    m7bbco_00bba_odBoxOk 2
      ⟨4313, 4321, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_50 :
    m7bbco_00bba_odBoxOk 2
      ⟨4321, 4329, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_51 :
    m7bbco_00bba_odBoxOk 2
      ⟨4329, 4337, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_52 :
    m7bbco_00bba_odBoxOk 2
      ⟨4337, 4345, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_53 :
    m7bbco_00bba_odBoxOk 2
      ⟨4345, 4353, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_54 :
    m7bbco_00bba_odBoxOk 2
      ⟨4353, 4361, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_55 :
    m7bbco_00bba_odBoxOk 2
      ⟨4361, 4369, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_56 :
    m7bbco_00bba_odBoxOk 2
      ⟨4369, 4377, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_57 :
    m7bbco_00bba_odBoxOk 2
      ⟨4377, 4385, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_58 :
    m7bbco_00bba_odBoxOk 2
      ⟨4385, 4393, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_59 :
    m7bbco_00bba_odBoxOk 2
      ⟨4393, 4401, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_60 :
    m7bbco_00bba_odBoxOk 2
      ⟨4401, 4409, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_61 :
    m7bbco_00bba_odBoxOk 2
      ⟨4409, 4417, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_62 :
    m7bbco_00bba_odBoxOk 2
      ⟨4417, 4425, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_63 :
    m7bbco_00bba_odBoxOk 2
      ⟨4425, 4433, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_64 :
    m7bbco_00bba_odBoxOk 2
      ⟨4433, 4441, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_65 :
    m7bbco_00bba_odBoxOk 2
      ⟨4441, 4449, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_66 :
    m7bbco_00bba_odBoxOk 2
      ⟨4449, 4457, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_67 :
    m7bbco_00bba_odBoxOk 2
      ⟨4457, 4465, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_68 :
    m7bbco_00bba_odBoxOk 2
      ⟨4465, 4473, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_69 :
    m7bbco_00bba_odBoxOk 2
      ⟨4473, 4481, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_70 :
    m7bbco_00bba_odBoxOk 2
      ⟨4481, 4489, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_71 :
    m7bbco_00bba_odBoxOk 2
      ⟨4489, 4497, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_72 :
    m7bbco_00bba_odBoxOk 2
      ⟨4497, 4505, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_73 :
    m7bbco_00bba_odBoxOk 2
      ⟨4505, 4513, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_74 :
    m7bbco_00bba_odBoxOk 2
      ⟨4513, 4521, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_75 :
    m7bbco_00bba_odBoxOk 2
      ⟨4521, 4537, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_76 :
    m7bbco_00bba_odBoxOk 2
      ⟨4537, 4553, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_77 :
    m7bbco_00bba_odBoxOk 2
      ⟨4553, 4569, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_78 :
    m7bbco_00bba_odBoxOk 2
      ⟨4569, 4585, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_79 :
    m7bbco_00bba_odBoxOk 2
      ⟨4585, 4601, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_80 :
    m7bbco_00bba_odBoxOk 2
      ⟨4601, 4617, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_81 :
    m7bbco_00bba_odBoxOk 2
      ⟨4617, 4633, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_82 :
    m7bbco_00bba_odBoxOk 2
      ⟨4633, 4649, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_83 :
    m7bbco_00bba_odBoxOk 2
      ⟨4649, 4665, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_84 :
    m7bbco_00bba_odBoxOk 2
      ⟨4665, 4681, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_85 :
    m7bbco_00bba_odBoxOk 2
      ⟨4681, 4697, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_86 :
    m7bbco_00bba_odBoxOk 2
      ⟨4697, 4713, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_87 :
    m7bbco_00bba_odBoxOk 2
      ⟨4713, 4729, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_88 :
    m7bbco_00bba_odBoxOk 2
      ⟨4729, 4745, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_89 :
    m7bbco_00bba_odBoxOk 2
      ⟨4745, 4761, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_90 :
    m7bbco_00bba_odBoxOk 2
      ⟨4761, 4793, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_g0_91 :
    m7bbco_00bba_odBoxOk 2
      ⟨4793, 4817, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m7bbco_00bba_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3585, 3601, 1024, 45, 12, 1, false⟩, ⟨3601, 3617, 1024, 45, 13, 1, false⟩,
   ⟨3617, 3633, 1024, 45, 13, 1, false⟩, ⟨3633, 3649, 1024, 45, 13, 1, false⟩,
   ⟨3649, 3665, 1024, 45, 13, 1, false⟩, ⟨3665, 3681, 1024, 45, 13, 1, false⟩,
   ⟨3681, 3697, 1024, 45, 13, 1, false⟩, ⟨3697, 3713, 1024, 45, 13, 1, false⟩,
   ⟨3713, 3729, 1024, 45, 13, 1, false⟩, ⟨3729, 3745, 1024, 45, 13, 1, false⟩,
   ⟨3745, 3761, 1024, 45, 13, 1, false⟩, ⟨3761, 3777, 1024, 45, 13, 1, false⟩,
   ⟨3777, 3793, 1024, 45, 14, 1, false⟩, ⟨3793, 3809, 1024, 45, 14, 1, false⟩,
   ⟨3809, 3825, 1024, 45, 14, 1, false⟩, ⟨3825, 3841, 1024, 45, 14, 1, false⟩,
   ⟨3841, 3857, 1024, 45, 14, 1, false⟩, ⟨3857, 3873, 1024, 45, 14, 1, false⟩,
   ⟨3873, 3889, 1024, 45, 13, 1, false⟩, ⟨3889, 3905, 1024, 45, 13, 1, false⟩,
   ⟨3905, 3921, 1024, 45, 13, 1, false⟩, ⟨3921, 3937, 1024, 45, 13, 1, false⟩,
   ⟨3937, 3953, 1024, 45, 13, 1, false⟩, ⟨3953, 3969, 1024, 45, 13, 1, false⟩,
   ⟨3969, 3985, 1024, 45, 13, 1, false⟩, ⟨3985, 4001, 1024, 45, 13, 1, false⟩,
   ⟨4001, 4017, 1024, 45, 13, 1, false⟩, ⟨4017, 4033, 1024, 45, 13, 1, false⟩,
   ⟨4033, 4049, 1024, 45, 13, 1, false⟩, ⟨4049, 4065, 1024, 45, 13, 1, false⟩,
   ⟨4065, 4081, 1024, 45, 13, 1, false⟩, ⟨4081, 4097, 1024, 45, 14, 1, false⟩,
   ⟨4097, 4113, 1024, 44, 14, 1, false⟩, ⟨4113, 4129, 1024, 44, 14, 1, false⟩,
   ⟨4129, 4145, 1024, 44, 14, 1, false⟩, ⟨4145, 4161, 1024, 44, 14, 1, false⟩,
   ⟨4161, 4177, 1024, 44, 14, 1, false⟩, ⟨4177, 4193, 1024, 44, 14, 1, false⟩,
   ⟨4193, 4209, 1024, 44, 15, 1, false⟩, ⟨4209, 4225, 1024, 44, 15, 1, false⟩,
   ⟨4225, 4241, 1024, 44, 15, 1, false⟩, ⟨4241, 4257, 1024, 44, 16, 1, false⟩,
   ⟨4257, 4265, 1024, 44, 13, 1, false⟩, ⟨4265, 4273, 1024, 44, 13, 1, false⟩,
   ⟨4273, 4281, 1024, 44, 13, 1, false⟩, ⟨4281, 4289, 1024, 44, 13, 1, false⟩,
   ⟨4289, 4297, 1024, 44, 14, 1, false⟩, ⟨4297, 4305, 1024, 44, 14, 1, false⟩,
   ⟨4305, 4313, 1024, 44, 14, 1, false⟩, ⟨4313, 4321, 1024, 44, 14, 1, false⟩,
   ⟨4321, 4329, 1024, 44, 14, 1, false⟩, ⟨4329, 4337, 1024, 44, 14, 1, false⟩,
   ⟨4337, 4345, 1024, 44, 14, 1, false⟩, ⟨4345, 4353, 1024, 44, 14, 1, false⟩,
   ⟨4353, 4361, 1024, 44, 15, 1, false⟩, ⟨4361, 4369, 1024, 44, 15, 1, false⟩,
   ⟨4369, 4377, 1024, 44, 15, 1, false⟩, ⟨4377, 4385, 1024, 44, 15, 1, false⟩,
   ⟨4385, 4393, 1024, 44, 15, 1, false⟩, ⟨4393, 4401, 1024, 44, 15, 1, false⟩]
private def m7bbco_00bba_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4401, 4409, 1024, 44, 15, 1, false⟩, ⟨4409, 4417, 1024, 44, 15, 1, false⟩,
   ⟨4417, 4425, 1024, 44, 15, 1, false⟩, ⟨4425, 4433, 1024, 44, 15, 1, false⟩,
   ⟨4433, 4441, 1024, 44, 15, 1, false⟩, ⟨4441, 4449, 1024, 44, 15, 1, false⟩,
   ⟨4449, 4457, 1024, 44, 14, 1, false⟩, ⟨4457, 4465, 1024, 44, 14, 1, false⟩,
   ⟨4465, 4473, 1024, 44, 14, 1, false⟩, ⟨4473, 4481, 1024, 44, 14, 1, false⟩,
   ⟨4481, 4489, 1024, 44, 14, 1, false⟩, ⟨4489, 4497, 1024, 44, 14, 1, false⟩,
   ⟨4497, 4505, 1024, 44, 13, 1, false⟩, ⟨4505, 4513, 1024, 44, 13, 1, false⟩,
   ⟨4513, 4521, 1024, 44, 13, 1, false⟩, ⟨4521, 4537, 1024, 44, 16, 1, false⟩,
   ⟨4537, 4553, 1024, 44, 15, 1, false⟩, ⟨4553, 4569, 1024, 44, 14, 1, false⟩,
   ⟨4569, 4585, 1024, 44, 14, 1, false⟩, ⟨4585, 4601, 1024, 44, 13, 1, false⟩,
   ⟨4601, 4617, 1024, 44, 13, 1, false⟩, ⟨4617, 4633, 1024, 44, 13, 1, false⟩,
   ⟨4633, 4649, 1024, 44, 13, 1, false⟩, ⟨4649, 4665, 1024, 44, 13, 1, false⟩,
   ⟨4665, 4681, 1024, 44, 12, 1, false⟩, ⟨4681, 4697, 1024, 44, 12, 1, false⟩,
   ⟨4697, 4713, 1024, 44, 12, 1, false⟩, ⟨4713, 4729, 1024, 44, 12, 1, false⟩,
   ⟨4729, 4745, 1024, 44, 12, 1, false⟩, ⟨4745, 4761, 1024, 44, 12, 1, false⟩,
   ⟨4761, 4793, 1024, 44, 14, 1, false⟩, ⟨4793, 4817, 1024, 44, 12, 1, false⟩]
private def m7bbco_00bba_od2_g0_boxes : List OddFastBox :=
  m7bbco_00bba_od2_g0_boxes_c0 ++ m7bbco_00bba_od2_g0_boxes_c1
private theorem m7bbco_00bba_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 2 48 1 4817 1024
      4401 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 2 48 1 4817 1024
      3585 1024 (m7bbco_00bba_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_59 <|
  hr
private theorem m7bbco_00bba_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 2 48 1 4817 1024
      4401 1024 m7bbco_00bba_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od2_g0_91 <|
  checkOddSegFast_nil (by decide)
private theorem m7bbco_00bba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 2 48 1 4817 1024
      3585 1024 m7bbco_00bba_od2_g0_boxes = true :=
  m7bbco_00bba_od2_g0_ok_s0 <|
  m7bbco_00bba_od2_g0_ok_last

private theorem m7bbco_00bba_od2_g0 :
    OnRect 8228 8240 21690 21705 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbco_00bba_alpha 48 1 2
        3585 1024 4817 1024) :=
  m7bbco_00bba_gOddSeg 2 3585 1024 (by decide) 4817 1024 (by decide)
    m7bbco_00bba_od2_g0_boxes rfl m7bbco_00bba_od2_g0_ok

private theorem m7bbco_00bba_od3_g0_0 :
    m7bbco_00bba_odBoxOk 3
      ⟨2183, 2199, 512, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_1 :
    m7bbco_00bba_odBoxOk 3
      ⟨2199, 2207, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_2 :
    m7bbco_00bba_odBoxOk 3
      ⟨2207, 2215, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_3 :
    m7bbco_00bba_odBoxOk 3
      ⟨2215, 2223, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_4 :
    m7bbco_00bba_odBoxOk 3
      ⟨2223, 2231, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_5 :
    m7bbco_00bba_odBoxOk 3
      ⟨2231, 2239, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_6 :
    m7bbco_00bba_odBoxOk 3
      ⟨2239, 2247, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_7 :
    m7bbco_00bba_odBoxOk 3
      ⟨2247, 2255, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_8 :
    m7bbco_00bba_odBoxOk 3
      ⟨2255, 2263, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_9 :
    m7bbco_00bba_odBoxOk 3
      ⟨2263, 2271, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_10 :
    m7bbco_00bba_odBoxOk 3
      ⟨2271, 2279, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_11 :
    m7bbco_00bba_odBoxOk 3
      ⟨2279, 2287, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_12 :
    m7bbco_00bba_odBoxOk 3
      ⟨2287, 2295, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_13 :
    m7bbco_00bba_odBoxOk 3
      ⟨2295, 2303, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_14 :
    m7bbco_00bba_odBoxOk 3
      ⟨2303, 2311, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_15 :
    m7bbco_00bba_odBoxOk 3
      ⟨2311, 2315, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_16 :
    m7bbco_00bba_odBoxOk 3
      ⟨2315, 2319, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_17 :
    m7bbco_00bba_odBoxOk 3
      ⟨2319, 2323, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_18 :
    m7bbco_00bba_odBoxOk 3
      ⟨2323, 2327, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_19 :
    m7bbco_00bba_odBoxOk 3
      ⟨2327, 2331, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_20 :
    m7bbco_00bba_odBoxOk 3
      ⟨2331, 2335, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_21 :
    m7bbco_00bba_odBoxOk 3
      ⟨2335, 2339, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_22 :
    m7bbco_00bba_odBoxOk 3
      ⟨2339, 2343, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_23 :
    m7bbco_00bba_odBoxOk 3
      ⟨2343, 2347, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_24 :
    m7bbco_00bba_odBoxOk 3
      ⟨2347, 2351, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_25 :
    m7bbco_00bba_odBoxOk 3
      ⟨2351, 2355, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_26 :
    m7bbco_00bba_odBoxOk 3
      ⟨2355, 2363, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_27 :
    m7bbco_00bba_odBoxOk 3
      ⟨2363, 2371, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_28 :
    m7bbco_00bba_odBoxOk 3
      ⟨2371, 2379, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_29 :
    m7bbco_00bba_odBoxOk 3
      ⟨2379, 2387, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_30 :
    m7bbco_00bba_odBoxOk 3
      ⟨2387, 2395, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_31 :
    m7bbco_00bba_odBoxOk 3
      ⟨2395, 2403, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_32 :
    m7bbco_00bba_odBoxOk 3
      ⟨2403, 2411, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_33 :
    m7bbco_00bba_odBoxOk 3
      ⟨2411, 2419, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_34 :
    m7bbco_00bba_odBoxOk 3
      ⟨2419, 2427, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_35 :
    m7bbco_00bba_odBoxOk 3
      ⟨2427, 2435, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_36 :
    m7bbco_00bba_odBoxOk 3
      ⟨2435, 2443, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_37 :
    m7bbco_00bba_odBoxOk 3
      ⟨2443, 2451, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_38 :
    m7bbco_00bba_odBoxOk 3
      ⟨2451, 2459, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_39 :
    m7bbco_00bba_odBoxOk 3
      ⟨2459, 2467, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_40 :
    m7bbco_00bba_odBoxOk 3
      ⟨2467, 2475, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_41 :
    m7bbco_00bba_odBoxOk 3
      ⟨2475, 2483, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_42 :
    m7bbco_00bba_odBoxOk 3
      ⟨2483, 2491, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_43 :
    m7bbco_00bba_odBoxOk 3
      ⟨2491, 2499, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_44 :
    m7bbco_00bba_odBoxOk 3
      ⟨2499, 2507, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_45 :
    m7bbco_00bba_odBoxOk 3
      ⟨2507, 2515, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_46 :
    m7bbco_00bba_odBoxOk 3
      ⟨2515, 2523, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_47 :
    m7bbco_00bba_odBoxOk 3
      ⟨2523, 2531, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_48 :
    m7bbco_00bba_odBoxOk 3
      ⟨2531, 2539, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_49 :
    m7bbco_00bba_odBoxOk 3
      ⟨2539, 2547, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_50 :
    m7bbco_00bba_odBoxOk 3
      ⟨2547, 2555, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_51 :
    m7bbco_00bba_odBoxOk 3
      ⟨2555, 2563, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_52 :
    m7bbco_00bba_odBoxOk 3
      ⟨2563, 2571, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_53 :
    m7bbco_00bba_odBoxOk 3
      ⟨2571, 2579, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_54 :
    m7bbco_00bba_odBoxOk 3
      ⟨2579, 2587, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_55 :
    m7bbco_00bba_odBoxOk 3
      ⟨2587, 2595, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_56 :
    m7bbco_00bba_odBoxOk 3
      ⟨2595, 2611, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_57 :
    m7bbco_00bba_odBoxOk 3
      ⟨2611, 2621, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od3_g0_58 :
    m7bbco_00bba_odBoxOk 3
      ⟨2621, 2631, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m7bbco_00bba_od3_g0_boxes : List OddFastBox :=
  [⟨2183, 2199, 512, 44, 15, 4, true⟩, ⟨2199, 2207, 512, 44, 13, 1, true⟩,
   ⟨2207, 2215, 512, 44, 13, 1, true⟩, ⟨2215, 2223, 512, 44, 13, 1, true⟩,
   ⟨2223, 2231, 512, 44, 14, 1, true⟩, ⟨2231, 2239, 512, 44, 14, 1, true⟩,
   ⟨2239, 2247, 512, 44, 14, 1, true⟩, ⟨2247, 2255, 512, 44, 14, 1, true⟩,
   ⟨2255, 2263, 512, 44, 14, 1, true⟩, ⟨2263, 2271, 512, 44, 14, 1, true⟩,
   ⟨2271, 2279, 512, 44, 14, 1, true⟩, ⟨2279, 2287, 512, 44, 14, 1, true⟩,
   ⟨2287, 2295, 512, 44, 14, 1, true⟩, ⟨2295, 2303, 512, 44, 14, 1, true⟩,
   ⟨2303, 2311, 512, 44, 14, 1, true⟩, ⟨2311, 2315, 512, 44, 14, 1, false⟩,
   ⟨2315, 2319, 512, 44, 14, 1, false⟩, ⟨2319, 2323, 512, 44, 14, 1, false⟩,
   ⟨2323, 2327, 512, 44, 14, 1, false⟩, ⟨2327, 2331, 512, 44, 14, 1, false⟩,
   ⟨2331, 2335, 512, 44, 13, 1, false⟩, ⟨2335, 2339, 512, 44, 13, 1, false⟩,
   ⟨2339, 2343, 512, 44, 13, 1, false⟩, ⟨2343, 2347, 512, 44, 13, 1, false⟩,
   ⟨2347, 2351, 512, 44, 13, 1, false⟩, ⟨2351, 2355, 512, 44, 13, 1, false⟩,
   ⟨2355, 2363, 512, 44, 16, 1, false⟩, ⟨2363, 2371, 512, 44, 14, 1, false⟩,
   ⟨2371, 2379, 512, 44, 14, 1, false⟩, ⟨2379, 2387, 512, 44, 14, 1, false⟩,
   ⟨2387, 2395, 512, 44, 14, 1, false⟩, ⟨2395, 2403, 512, 44, 14, 1, false⟩,
   ⟨2403, 2411, 512, 44, 14, 1, false⟩, ⟨2411, 2419, 512, 44, 13, 1, false⟩,
   ⟨2419, 2427, 512, 44, 13, 1, false⟩, ⟨2427, 2435, 512, 44, 13, 1, false⟩,
   ⟨2435, 2443, 512, 44, 13, 1, false⟩, ⟨2443, 2451, 512, 44, 13, 1, false⟩,
   ⟨2451, 2459, 512, 44, 13, 1, false⟩, ⟨2459, 2467, 512, 44, 13, 1, false⟩,
   ⟨2467, 2475, 512, 44, 13, 1, false⟩, ⟨2475, 2483, 512, 44, 13, 1, false⟩,
   ⟨2483, 2491, 512, 44, 12, 1, false⟩, ⟨2491, 2499, 512, 44, 12, 1, false⟩,
   ⟨2499, 2507, 512, 44, 12, 1, false⟩, ⟨2507, 2515, 512, 44, 12, 1, false⟩,
   ⟨2515, 2523, 512, 44, 12, 1, false⟩, ⟨2523, 2531, 512, 44, 12, 1, false⟩,
   ⟨2531, 2539, 512, 44, 12, 1, false⟩, ⟨2539, 2547, 512, 44, 12, 1, false⟩,
   ⟨2547, 2555, 512, 44, 12, 1, false⟩, ⟨2555, 2563, 512, 44, 12, 1, false⟩,
   ⟨2563, 2571, 512, 43, 12, 1, false⟩, ⟨2571, 2579, 512, 43, 12, 1, false⟩,
   ⟨2579, 2587, 512, 43, 12, 1, false⟩, ⟨2587, 2595, 512, 43, 12, 1, false⟩,
   ⟨2595, 2611, 512, 43, 14, 1, false⟩, ⟨2611, 2621, 512, 43, 12, 1, false⟩,
   ⟨2621, 2631, 512, 43, 12, 1, false⟩]
private theorem m7bbco_00bba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 3 48 1 2631 512 2183 512 m7bbco_00bba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od3_g0_58 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbco_00bba_od3_g0 :
    OnRect 8228 8240 21690 21705 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbco_00bba_alpha 48 1 3
        2183 512 2631 512) :=
  m7bbco_00bba_gOddSeg 3 2183 512 (by decide) 2631 512 (by decide)
    m7bbco_00bba_od3_g0_boxes rfl m7bbco_00bba_od3_g0_ok

private theorem m7bbco_00bba_od4_g0_0 :
    m7bbco_00bba_odBoxOk 4
      ⟨1545, 1549, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od4_g0_1 :
    m7bbco_00bba_odBoxOk 4
      ⟨1549, 1553, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od4_g0_2 :
    m7bbco_00bba_odBoxOk 4
      ⟨1553, 1557, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od4_g0_3 :
    m7bbco_00bba_odBoxOk 4
      ⟨1557, 1561, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od4_g0_4 :
    m7bbco_00bba_odBoxOk 4
      ⟨1561, 1565, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od4_g0_5 :
    m7bbco_00bba_odBoxOk 4
      ⟨1565, 1569, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od4_g0_6 :
    m7bbco_00bba_odBoxOk 4
      ⟨1569, 1573, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od4_g0_7 :
    m7bbco_00bba_odBoxOk 4
      ⟨1573, 1577, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m7bbco_00bba_od4_g0_boxes : List OddFastBox :=
  [⟨1545, 1549, 256, 42, 12, 1, false⟩, ⟨1549, 1553, 256, 42, 13, 1, false⟩,
   ⟨1553, 1557, 256, 42, 14, 1, false⟩, ⟨1557, 1561, 256, 42, 15, 1, false⟩,
   ⟨1561, 1565, 256, 42, 15, 1, false⟩, ⟨1565, 1569, 256, 42, 13, 1, false⟩,
   ⟨1569, 1573, 256, 42, 12, 1, false⟩, ⟨1573, 1577, 256, 42, 11, 1, false⟩]
private theorem m7bbco_00bba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 4 48 1 1577 256 1545 256 m7bbco_00bba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbco_00bba_od4_g0 :
    OnRect 8228 8240 21690 21705 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbco_00bba_alpha 48 1 4
        1545 256 1577 256) :=
  m7bbco_00bba_gOddSeg 4 1545 256 (by decide) 1577 256 (by decide)
    m7bbco_00bba_od4_g0_boxes rfl m7bbco_00bba_od4_g0_ok

private theorem m7bbco_00bba_od5_g0_0 :
    m7bbco_00bba_odBoxOk 5
      ⟨6495, 6519, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od5_g0_1 :
    m7bbco_00bba_odBoxOk 5
      ⟨6519, 6543, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private def m7bbco_00bba_od5_g0_boxes : List OddFastBox :=
  [⟨6495, 6519, 1024, 42, 14, 1, true⟩, ⟨6519, 6543, 1024, 42, 14, 1, true⟩]
private theorem m7bbco_00bba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 5 48 1 6543 1024 6495 1024 m7bbco_00bba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od5_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbco_00bba_od5_g0 :
    OnRect 8228 8240 21690 21705 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbco_00bba_alpha 48 1 5
        6495 1024 6543 1024) :=
  m7bbco_00bba_gOddSeg 5 6495 1024 (by decide) 6543 1024 (by decide)
    m7bbco_00bba_od5_g0_boxes rfl m7bbco_00bba_od5_g0_ok

private theorem m7bbco_00bba_od5_g1_0 :
    m7bbco_00bba_odBoxOk 5
      ⟨3543, 3553, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od5_g1_1 :
    m7bbco_00bba_odBoxOk 5
      ⟨3553, 3563, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od5_g1_2 :
    m7bbco_00bba_odBoxOk 5
      ⟨3563, 3573, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od5_g1_3 :
    m7bbco_00bba_odBoxOk 5
      ⟨3573, 3583, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od5_g1_4 :
    m7bbco_00bba_odBoxOk 5
      ⟨3583, 3593, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od5_g1_5 :
    m7bbco_00bba_odBoxOk 5
      ⟨3593, 3603, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od5_g1_6 :
    m7bbco_00bba_odBoxOk 5
      ⟨3603, 3613, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od5_g1_7 :
    m7bbco_00bba_odBoxOk 5
      ⟨3613, 3623, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m7bbco_00bba_od5_g1_boxes : List OddFastBox :=
  [⟨3543, 3553, 512, 42, 12, 1, false⟩, ⟨3553, 3563, 512, 42, 12, 1, false⟩,
   ⟨3563, 3573, 512, 42, 12, 1, false⟩, ⟨3573, 3583, 512, 42, 12, 1, false⟩,
   ⟨3583, 3593, 512, 42, 11, 1, false⟩, ⟨3593, 3603, 512, 41, 11, 1, false⟩,
   ⟨3603, 3613, 512, 41, 11, 1, false⟩, ⟨3613, 3623, 512, 41, 11, 1, false⟩]
private theorem m7bbco_00bba_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 5 48 1 3623 512 3543 512 m7bbco_00bba_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od5_g1_7 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbco_00bba_od5_g1 :
    OnRect 8228 8240 21690 21705 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbco_00bba_alpha 48 1 5
        3543 512 3623 512) :=
  m7bbco_00bba_gOddSeg 5 3543 512 (by decide) 3623 512 (by decide)
    m7bbco_00bba_od5_g1_boxes rfl m7bbco_00bba_od5_g1_ok

private theorem m7bbco_00bba_od6_g0_0 :
    m7bbco_00bba_odBoxOk 6
      ⟨3909, 3914, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_g0_1 :
    m7bbco_00bba_odBoxOk 6
      ⟨3914, 3919, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_g0_2 :
    m7bbco_00bba_odBoxOk 6
      ⟨3919, 3924, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_g0_3 :
    m7bbco_00bba_odBoxOk 6
      ⟨3924, 3929, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_g0_4 :
    m7bbco_00bba_odBoxOk 6
      ⟨3929, 3934, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_g0_5 :
    m7bbco_00bba_odBoxOk 6
      ⟨3934, 3939, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_g0_6 :
    m7bbco_00bba_odBoxOk 6
      ⟨3939, 3944, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_g0_7 :
    m7bbco_00bba_odBoxOk 6
      ⟨3944, 3949, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m7bbco_00bba_od6_g0_boxes : List OddFastBox :=
  [⟨3909, 3914, 512, 41, 12, 1, false⟩, ⟨3914, 3919, 512, 41, 13, 1, false⟩,
   ⟨3919, 3924, 512, 41, 13, 1, false⟩, ⟨3924, 3929, 512, 41, 14, 1, false⟩,
   ⟨3929, 3934, 512, 41, 14, 1, false⟩, ⟨3934, 3939, 512, 41, 13, 1, false⟩,
   ⟨3939, 3944, 512, 41, 13, 1, false⟩, ⟨3944, 3949, 512, 41, 12, 1, false⟩]
private theorem m7bbco_00bba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 6 48 1 3949 512 3909 512 m7bbco_00bba_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_00bba_od6_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbco_00bba_od6_g0 :
    OnRect 8228 8240 21690 21705 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbco_00bba_alpha 48 1 6
        3909 512 3949 512) :=
  m7bbco_00bba_gOddSeg 6 3909 512 (by decide) 3949 512 (by decide)
    m7bbco_00bba_od6_g0_boxes rfl m7bbco_00bba_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
