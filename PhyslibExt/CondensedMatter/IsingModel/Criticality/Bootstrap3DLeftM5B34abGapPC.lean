/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B34abCore

/-!
# Tile-level gap boxes for `m5b_34ab` (windows the parent `pcp081` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m5b_34ab_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m5b_34ab_m11 m5b_34ab_m12 m5b_34ab_m22
      m5b_34ab_m11Col m5b_34ab_m12Col m5b_34ab_m22Col
      m5b_34ab_hsI m5b_34ab_hσI m5b_34ab_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2045 2048 5280 5290 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_34ab_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_34ab_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m5b_34ab_m11 m5b_34ab_m12 m5b_34ab_m22
    m5b_34ab_m11Col m5b_34ab_m12Col m5b_34ab_m22Col
    (by decide) (by decide) (by decide) m5b_34ab_mat_ok
    m5b_34ab_m11Col_ok m5b_34ab_m12Col_ok m5b_34ab_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m5b_34ab_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m5b_34ab_pPos m5b_34ab_pNeg
      m5b_34ab_pPosCol m5b_34ab_pNegCol
      2045 2048 5280 5290 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2045 2048 5280 5290 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_34ab_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m5b_34ab_δ0I.Mem s35_scale
      (((5280 + 5290 - (2045 + 2048) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m5b_34ab_hδI.Mem s35_scale
      (((5290 - 5280 + (2048 - 2045) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_34ab_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_34ab_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m5b_34ab_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m5b_34ab_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_34ab_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m5b_34ab_psi_ok
    m5b_34ab_pPosCol_ok m5b_34ab_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m5b_34ab_ev6_g0_0 :
    m5b_34ab_evBoxOk 6
      ⟨1792, 1793, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34ab_ev6_g0_1 :
    m5b_34ab_evBoxOk 6
      ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34ab_ev6_g0_2 :
    m5b_34ab_evBoxOk 6
      ⟨1795, 1796, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private def m5b_34ab_ev6_g0_boxes : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 6, 1⟩, ⟨1793, 1795, 256, 21, 6, 1⟩, ⟨1795, 1796, 256, 25, 5, 1⟩]
private theorem m5b_34ab_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m5b_34ab_m11 m5b_34ab_m12 m5b_34ab_m22
      m5b_34ab_m11Col m5b_34ab_m12Col m5b_34ab_m22Col
      m5b_34ab_hsI m5b_34ab_hσI m5b_34ab_heI
      6 48 1 1796 256 1792 256 m5b_34ab_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m5b_34ab_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_34ab_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_34ab_ev6_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m5b_34ab_ev6_g0 :
    OnRect 2045 2048 5280 5290 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_34ab_alpha 48 1 6
        1792 256 1796 256) :=
  m5b_34ab_gEvenSeg 6 1792 256 (by decide) 1796 256 (by decide)
    m5b_34ab_ev6_g0_boxes rfl m5b_34ab_ev6_g0_ok

private theorem m5b_34ab_od2_g0_0 :
    m5b_34ab_odBoxOk 2
      ⟨3387, 3451, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_1 :
    m5b_34ab_odBoxOk 2
      ⟨3451, 3483, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_2 :
    m5b_34ab_odBoxOk 2
      ⟨3483, 3515, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_3 :
    m5b_34ab_odBoxOk 2
      ⟨3515, 3547, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_4 :
    m5b_34ab_odBoxOk 2
      ⟨3547, 3579, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_5 :
    m5b_34ab_odBoxOk 2
      ⟨3579, 3611, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_6 :
    m5b_34ab_odBoxOk 2
      ⟨3611, 3627, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_7 :
    m5b_34ab_odBoxOk 2
      ⟨3627, 3643, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_8 :
    m5b_34ab_odBoxOk 2
      ⟨3643, 3659, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_9 :
    m5b_34ab_odBoxOk 2
      ⟨3659, 3675, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_10 :
    m5b_34ab_odBoxOk 2
      ⟨3675, 3691, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_11 :
    m5b_34ab_odBoxOk 2
      ⟨3691, 3707, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_12 :
    m5b_34ab_odBoxOk 2
      ⟨3707, 3723, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_13 :
    m5b_34ab_odBoxOk 2
      ⟨3723, 3739, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_14 :
    m5b_34ab_odBoxOk 2
      ⟨3739, 3755, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_15 :
    m5b_34ab_odBoxOk 2
      ⟨3755, 3787, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_16 :
    m5b_34ab_odBoxOk 2
      ⟨3787, 3819, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_17 :
    m5b_34ab_odBoxOk 2
      ⟨3819, 3851, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_18 :
    m5b_34ab_odBoxOk 2
      ⟨3851, 3883, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_19 :
    m5b_34ab_odBoxOk 2
      ⟨3883, 3915, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_20 :
    m5b_34ab_odBoxOk 2
      ⟨3915, 3947, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_21 :
    m5b_34ab_odBoxOk 2
      ⟨3947, 3979, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_22 :
    m5b_34ab_odBoxOk 2
      ⟨3979, 4011, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_23 :
    m5b_34ab_odBoxOk 2
      ⟨4011, 4043, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_24 :
    m5b_34ab_odBoxOk 2
      ⟨4043, 4075, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_25 :
    m5b_34ab_odBoxOk 2
      ⟨4075, 4107, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_26 :
    m5b_34ab_odBoxOk 2
      ⟨4107, 4139, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_27 :
    m5b_34ab_odBoxOk 2
      ⟨4139, 4171, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_28 :
    m5b_34ab_odBoxOk 2
      ⟨4171, 4203, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_29 :
    m5b_34ab_odBoxOk 2
      ⟨4203, 4235, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_30 :
    m5b_34ab_odBoxOk 2
      ⟨4235, 4267, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_31 :
    m5b_34ab_odBoxOk 2
      ⟨4267, 4283, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_32 :
    m5b_34ab_odBoxOk 2
      ⟨4283, 4299, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_33 :
    m5b_34ab_odBoxOk 2
      ⟨4299, 4315, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_34 :
    m5b_34ab_odBoxOk 2
      ⟨4315, 4331, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_35 :
    m5b_34ab_odBoxOk 2
      ⟨4331, 4347, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_36 :
    m5b_34ab_odBoxOk 2
      ⟨4347, 4363, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_37 :
    m5b_34ab_odBoxOk 2
      ⟨4363, 4379, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_38 :
    m5b_34ab_odBoxOk 2
      ⟨4379, 4395, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_39 :
    m5b_34ab_odBoxOk 2
      ⟨4395, 4411, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_40 :
    m5b_34ab_odBoxOk 2
      ⟨4411, 4427, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_41 :
    m5b_34ab_odBoxOk 2
      ⟨4427, 4443, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_42 :
    m5b_34ab_odBoxOk 2
      ⟨4443, 4459, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_43 :
    m5b_34ab_odBoxOk 2
      ⟨4459, 4475, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_44 :
    m5b_34ab_odBoxOk 2
      ⟨4475, 4491, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_45 :
    m5b_34ab_odBoxOk 2
      ⟨4491, 4507, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_46 :
    m5b_34ab_odBoxOk 2
      ⟨4507, 4523, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_47 :
    m5b_34ab_odBoxOk 2
      ⟨4523, 4539, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_48 :
    m5b_34ab_odBoxOk 2
      ⟨4539, 4555, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_49 :
    m5b_34ab_odBoxOk 2
      ⟨4555, 4571, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_50 :
    m5b_34ab_odBoxOk 2
      ⟨4571, 4587, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_51 :
    m5b_34ab_odBoxOk 2
      ⟨4587, 4603, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_52 :
    m5b_34ab_odBoxOk 2
      ⟨4603, 4619, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_53 :
    m5b_34ab_odBoxOk 2
      ⟨4619, 4635, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_54 :
    m5b_34ab_odBoxOk 2
      ⟨4635, 4667, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_55 :
    m5b_34ab_odBoxOk 2
      ⟨4667, 4699, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_56 :
    m5b_34ab_odBoxOk 2
      ⟨4699, 4731, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_57 :
    m5b_34ab_odBoxOk 2
      ⟨4731, 4763, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_58 :
    m5b_34ab_odBoxOk 2
      ⟨4763, 4795, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_59 :
    m5b_34ab_odBoxOk 2
      ⟨4795, 4827, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_60 :
    m5b_34ab_odBoxOk 2
      ⟨4827, 4859, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_61 :
    m5b_34ab_odBoxOk 2
      ⟨4859, 4891, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_62 :
    m5b_34ab_odBoxOk 2
      ⟨4891, 4923, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_63 :
    m5b_34ab_odBoxOk 2
      ⟨4923, 4987, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od2_g0_64 :
    m5b_34ab_odBoxOk 2
      ⟨4987, 5019, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_34ab_od2_g0_boxes : List OddFastBox :=
  [⟨3387, 3451, 1024, 45, 12, 1, true⟩, ⟨3451, 3483, 1024, 45, 11, 1, true⟩,
   ⟨3483, 3515, 1024, 45, 12, 1, true⟩, ⟨3515, 3547, 1024, 45, 12, 1, true⟩,
   ⟨3547, 3579, 1024, 45, 12, 1, true⟩, ⟨3579, 3611, 1024, 45, 12, 1, true⟩,
   ⟨3611, 3627, 1024, 45, 12, 1, false⟩, ⟨3627, 3643, 1024, 45, 12, 1, false⟩,
   ⟨3643, 3659, 1024, 45, 12, 1, false⟩, ⟨3659, 3675, 1024, 45, 12, 1, false⟩,
   ⟨3675, 3691, 1024, 45, 12, 1, false⟩, ⟨3691, 3707, 1024, 45, 12, 1, false⟩,
   ⟨3707, 3723, 1024, 45, 12, 1, false⟩, ⟨3723, 3739, 1024, 45, 12, 1, false⟩,
   ⟨3739, 3755, 1024, 45, 12, 1, false⟩, ⟨3755, 3787, 1024, 45, 15, 1, false⟩,
   ⟨3787, 3819, 1024, 45, 14, 1, false⟩, ⟨3819, 3851, 1024, 45, 13, 1, false⟩,
   ⟨3851, 3883, 1024, 45, 13, 1, false⟩, ⟨3883, 3915, 1024, 45, 13, 1, false⟩,
   ⟨3915, 3947, 1024, 45, 12, 1, false⟩, ⟨3947, 3979, 1024, 45, 12, 1, false⟩,
   ⟨3979, 4011, 1024, 45, 12, 1, false⟩, ⟨4011, 4043, 1024, 45, 12, 1, false⟩,
   ⟨4043, 4075, 1024, 45, 12, 1, false⟩, ⟨4075, 4107, 1024, 45, 12, 1, false⟩,
   ⟨4107, 4139, 1024, 44, 12, 1, false⟩, ⟨4139, 4171, 1024, 44, 13, 1, false⟩,
   ⟨4171, 4203, 1024, 44, 13, 1, false⟩, ⟨4203, 4235, 1024, 44, 13, 1, false⟩,
   ⟨4235, 4267, 1024, 44, 14, 1, false⟩, ⟨4267, 4283, 1024, 44, 12, 1, false⟩,
   ⟨4283, 4299, 1024, 44, 12, 1, false⟩, ⟨4299, 4315, 1024, 44, 12, 1, false⟩,
   ⟨4315, 4331, 1024, 44, 12, 1, false⟩, ⟨4331, 4347, 1024, 44, 12, 1, false⟩,
   ⟨4347, 4363, 1024, 44, 12, 1, false⟩, ⟨4363, 4379, 1024, 44, 13, 1, false⟩,
   ⟨4379, 4395, 1024, 44, 13, 1, false⟩, ⟨4395, 4411, 1024, 44, 13, 1, false⟩,
   ⟨4411, 4427, 1024, 44, 13, 1, false⟩, ⟨4427, 4443, 1024, 44, 13, 1, false⟩,
   ⟨4443, 4459, 1024, 44, 13, 1, false⟩, ⟨4459, 4475, 1024, 44, 13, 1, false⟩,
   ⟨4475, 4491, 1024, 44, 13, 1, false⟩, ⟨4491, 4507, 1024, 44, 13, 1, false⟩,
   ⟨4507, 4523, 1024, 44, 13, 1, false⟩, ⟨4523, 4539, 1024, 44, 13, 1, false⟩,
   ⟨4539, 4555, 1024, 44, 13, 1, false⟩, ⟨4555, 4571, 1024, 44, 13, 1, false⟩,
   ⟨4571, 4587, 1024, 44, 12, 1, false⟩, ⟨4587, 4603, 1024, 44, 12, 1, false⟩,
   ⟨4603, 4619, 1024, 44, 12, 1, false⟩, ⟨4619, 4635, 1024, 44, 12, 1, false⟩,
   ⟨4635, 4667, 1024, 44, 14, 1, false⟩, ⟨4667, 4699, 1024, 44, 12, 1, false⟩,
   ⟨4699, 4731, 1024, 44, 12, 1, false⟩, ⟨4731, 4763, 1024, 44, 12, 1, false⟩,
   ⟨4763, 4795, 1024, 44, 11, 1, false⟩, ⟨4795, 4827, 1024, 44, 11, 1, false⟩,
   ⟨4827, 4859, 1024, 44, 11, 1, false⟩, ⟨4859, 4891, 1024, 44, 10, 1, false⟩,
   ⟨4891, 4923, 1024, 44, 10, 1, false⟩, ⟨4923, 4987, 1024, 44, 12, 1, false⟩,
   ⟨4987, 5019, 1024, 44, 10, 1, false⟩]
private theorem m5b_34ab_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_34ab_pPos m5b_34ab_pNeg m5b_34ab_pPosCol m5b_34ab_pNegCol
      2045 2048 5280 5290 4000 2 48 1 5019 1024 3387 1024 m5b_34ab_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od2_g0_64 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_34ab_od2_g0 :
    OnRect 2045 2048 5280 5290 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_34ab_alpha 48 1 2
        3387 1024 5019 1024) :=
  m5b_34ab_gOddSeg 2 3387 1024 (by decide) 5019 1024 (by decide)
    m5b_34ab_od2_g0_boxes rfl m5b_34ab_od2_g0_ok

private theorem m5b_34ab_od3_g0_0 :
    m5b_34ab_odBoxOk 3
      ⟨2155, 2187, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_1 :
    m5b_34ab_odBoxOk 3
      ⟨2187, 2203, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_2 :
    m5b_34ab_odBoxOk 3
      ⟨2203, 2219, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_3 :
    m5b_34ab_odBoxOk 3
      ⟨2219, 2235, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_4 :
    m5b_34ab_odBoxOk 3
      ⟨2235, 2251, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_5 :
    m5b_34ab_odBoxOk 3
      ⟨2251, 2267, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_6 :
    m5b_34ab_odBoxOk 3
      ⟨2267, 2283, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_7 :
    m5b_34ab_odBoxOk 3
      ⟨2283, 2299, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_8 :
    m5b_34ab_odBoxOk 3
      ⟨2299, 2315, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_9 :
    m5b_34ab_odBoxOk 3
      ⟨2315, 2323, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_10 :
    m5b_34ab_odBoxOk 3
      ⟨2323, 2331, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_11 :
    m5b_34ab_odBoxOk 3
      ⟨2331, 2339, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_12 :
    m5b_34ab_odBoxOk 3
      ⟨2339, 2347, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_13 :
    m5b_34ab_odBoxOk 3
      ⟨2347, 2355, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_14 :
    m5b_34ab_odBoxOk 3
      ⟨2355, 2363, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_15 :
    m5b_34ab_odBoxOk 3
      ⟨2363, 2371, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_16 :
    m5b_34ab_odBoxOk 3
      ⟨2371, 2379, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_17 :
    m5b_34ab_odBoxOk 3
      ⟨2379, 2387, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_18 :
    m5b_34ab_odBoxOk 3
      ⟨2387, 2395, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_19 :
    m5b_34ab_odBoxOk 3
      ⟨2395, 2403, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_20 :
    m5b_34ab_odBoxOk 3
      ⟨2403, 2419, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_21 :
    m5b_34ab_odBoxOk 3
      ⟨2419, 2435, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_22 :
    m5b_34ab_odBoxOk 3
      ⟨2435, 2451, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_23 :
    m5b_34ab_odBoxOk 3
      ⟨2451, 2467, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_24 :
    m5b_34ab_odBoxOk 3
      ⟨2467, 2483, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_25 :
    m5b_34ab_odBoxOk 3
      ⟨2483, 2499, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_26 :
    m5b_34ab_odBoxOk 3
      ⟨2499, 2515, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_27 :
    m5b_34ab_odBoxOk 3
      ⟨2515, 2531, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od3_g0_28 :
    m5b_34ab_odBoxOk 3
      ⟨2531, 2555, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m5b_34ab_od3_g0_boxes : List OddFastBox :=
  [⟨2155, 2187, 512, 44, 14, 1, true⟩, ⟨2187, 2203, 512, 44, 11, 1, true⟩,
   ⟨2203, 2219, 512, 44, 11, 1, true⟩, ⟨2219, 2235, 512, 44, 11, 1, true⟩,
   ⟨2235, 2251, 512, 44, 11, 1, true⟩, ⟨2251, 2267, 512, 44, 11, 1, true⟩,
   ⟨2267, 2283, 512, 44, 12, 1, true⟩, ⟨2283, 2299, 512, 44, 12, 1, true⟩,
   ⟨2299, 2315, 512, 44, 12, 1, true⟩, ⟨2315, 2323, 512, 44, 11, 1, false⟩,
   ⟨2323, 2331, 512, 44, 11, 1, false⟩, ⟨2331, 2339, 512, 44, 12, 1, false⟩,
   ⟨2339, 2347, 512, 44, 12, 1, false⟩, ⟨2347, 2355, 512, 44, 12, 1, false⟩,
   ⟨2355, 2363, 512, 44, 12, 1, false⟩, ⟨2363, 2371, 512, 44, 12, 1, false⟩,
   ⟨2371, 2379, 512, 44, 12, 1, false⟩, ⟨2379, 2387, 512, 44, 11, 1, false⟩,
   ⟨2387, 2395, 512, 44, 11, 1, false⟩, ⟨2395, 2403, 512, 44, 11, 1, false⟩,
   ⟨2403, 2419, 512, 44, 14, 1, false⟩, ⟨2419, 2435, 512, 44, 13, 1, false⟩,
   ⟨2435, 2451, 512, 44, 12, 1, false⟩, ⟨2451, 2467, 512, 44, 12, 1, false⟩,
   ⟨2467, 2483, 512, 44, 11, 1, false⟩, ⟨2483, 2499, 512, 44, 11, 1, false⟩,
   ⟨2499, 2515, 512, 44, 11, 1, false⟩, ⟨2515, 2531, 512, 44, 11, 1, false⟩,
   ⟨2531, 2555, 512, 44, 11, 1, false⟩]
private theorem m5b_34ab_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_34ab_pPos m5b_34ab_pNeg m5b_34ab_pPosCol m5b_34ab_pNegCol
      2045 2048 5280 5290 4000 3 48 1 2555 512 2155 512 m5b_34ab_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od3_g0_28 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_34ab_od3_g0 :
    OnRect 2045 2048 5280 5290 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_34ab_alpha 48 1 3
        2155 512 2555 512) :=
  m5b_34ab_gOddSeg 3 2155 512 (by decide) 2555 512 (by decide)
    m5b_34ab_od3_g0_boxes rfl m5b_34ab_od3_g0_ok

private theorem m5b_34ab_od4_g0_0 :
    m5b_34ab_odBoxOk 4
      ⟨6075, 6111, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od4_g0_1 :
    m5b_34ab_odBoxOk 4
      ⟨6111, 6129, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od4_g0_2 :
    m5b_34ab_odBoxOk 4
      ⟨6129, 6147, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od4_g0_3 :
    m5b_34ab_odBoxOk 4
      ⟨6147, 6165, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od4_g0_4 :
    m5b_34ab_odBoxOk 4
      ⟨6165, 6183, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od4_g0_5 :
    m5b_34ab_odBoxOk 4
      ⟨6183, 6201, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od4_g0_6 :
    m5b_34ab_odBoxOk 4
      ⟨6201, 6219, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od4_g0_7 :
    m5b_34ab_odBoxOk 4
      ⟨6219, 6237, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od4_g0_8 :
    m5b_34ab_odBoxOk 4
      ⟨6237, 6255, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od4_g0_9 :
    m5b_34ab_odBoxOk 4
      ⟨6255, 6273, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od4_g0_10 :
    m5b_34ab_odBoxOk 4
      ⟨6273, 6291, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od4_g0_11 :
    m5b_34ab_odBoxOk 4
      ⟨6291, 6327, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od4_g0_12 :
    m5b_34ab_odBoxOk 4
      ⟨6327, 6363, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m5b_34ab_od4_g0_boxes : List OddFastBox :=
  [⟨6075, 6111, 1024, 43, 11, 1, false⟩, ⟨6111, 6129, 1024, 43, 11, 1, false⟩,
   ⟨6129, 6147, 1024, 43, 11, 1, false⟩, ⟨6147, 6165, 1024, 42, 12, 1, false⟩,
   ⟨6165, 6183, 1024, 42, 12, 1, false⟩, ⟨6183, 6201, 1024, 42, 13, 1, false⟩,
   ⟨6201, 6219, 1024, 42, 14, 1, false⟩, ⟨6219, 6237, 1024, 42, 13, 1, false⟩,
   ⟨6237, 6255, 1024, 42, 12, 1, false⟩, ⟨6255, 6273, 1024, 42, 12, 1, false⟩,
   ⟨6273, 6291, 1024, 42, 11, 1, false⟩, ⟨6291, 6327, 1024, 42, 12, 1, false⟩,
   ⟨6327, 6363, 1024, 42, 11, 1, false⟩]
private theorem m5b_34ab_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_34ab_pPos m5b_34ab_pNeg m5b_34ab_pPosCol m5b_34ab_pNegCol
      2045 2048 5280 5290 4000 4 48 1 6363 1024 6075 1024 m5b_34ab_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od4_g0_12 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_34ab_od4_g0 :
    OnRect 2045 2048 5280 5290 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_34ab_alpha 48 1 4
        6075 1024 6363 1024) :=
  m5b_34ab_gOddSeg 4 6075 1024 (by decide) 6363 1024 (by decide)
    m5b_34ab_od4_g0_boxes rfl m5b_34ab_od4_g0_ok

private theorem m5b_34ab_od5_g0_0 :
    m5b_34ab_odBoxOk 5
      ⟨7040, 7067, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od5_g0_1 :
    m5b_34ab_odBoxOk 5
      ⟨7067, 7094, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od5_g0_2 :
    m5b_34ab_odBoxOk 5
      ⟨7094, 7121, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od5_g0_3 :
    m5b_34ab_odBoxOk 5
      ⟨7121, 7148, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od5_g0_4 :
    m5b_34ab_odBoxOk 5
      ⟨7148, 7175, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od5_g0_5 :
    m5b_34ab_odBoxOk 5
      ⟨7175, 7202, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od5_g0_6 :
    m5b_34ab_odBoxOk 5
      ⟨7202, 7229, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od5_g0_7 :
    m5b_34ab_odBoxOk 5
      ⟨7229, 7256, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od5_g0_8 :
    m5b_34ab_odBoxOk 5
      ⟨7256, 7283, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od5_g0_9 :
    m5b_34ab_odBoxOk 5
      ⟨7283, 7310, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od5_g0_10 :
    m5b_34ab_odBoxOk 5
      ⟨7310, 7337, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od5_g0_11 :
    m5b_34ab_odBoxOk 5
      ⟨7337, 7364, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od5_g0_12 :
    m5b_34ab_odBoxOk 5
      ⟨7364, 7391, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od5_g0_13 :
    m5b_34ab_odBoxOk 5
      ⟨7391, 7418, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od5_g0_14 :
    m5b_34ab_odBoxOk 5
      ⟨7418, 7445, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od5_g0_15 :
    m5b_34ab_odBoxOk 5
      ⟨7445, 7472, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_34ab_od5_g0_boxes : List OddFastBox :=
  [⟨7040, 7067, 1024, 42, 11, 1, false⟩, ⟨7067, 7094, 1024, 42, 11, 1, false⟩,
   ⟨7094, 7121, 1024, 42, 11, 1, false⟩, ⟨7121, 7148, 1024, 42, 11, 1, false⟩,
   ⟨7148, 7175, 1024, 42, 11, 1, false⟩, ⟨7175, 7202, 1024, 41, 12, 1, false⟩,
   ⟨7202, 7229, 1024, 41, 12, 1, false⟩, ⟨7229, 7256, 1024, 41, 12, 1, false⟩,
   ⟨7256, 7283, 1024, 41, 12, 1, false⟩, ⟨7283, 7310, 1024, 41, 12, 1, false⟩,
   ⟨7310, 7337, 1024, 41, 12, 1, false⟩, ⟨7337, 7364, 1024, 41, 11, 1, false⟩,
   ⟨7364, 7391, 1024, 41, 11, 1, false⟩, ⟨7391, 7418, 1024, 41, 11, 1, false⟩,
   ⟨7418, 7445, 1024, 41, 10, 1, false⟩, ⟨7445, 7472, 1024, 41, 10, 1, false⟩]
private theorem m5b_34ab_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_34ab_pPos m5b_34ab_pNeg m5b_34ab_pPosCol m5b_34ab_pNegCol
      2045 2048 5280 5290 4000 5 48 1 7472 1024 7040 1024 m5b_34ab_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od5_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_34ab_od5_g0 :
    OnRect 2045 2048 5280 5290 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_34ab_alpha 48 1 5
        7040 1024 7472 1024) :=
  m5b_34ab_gOddSeg 5 7040 1024 (by decide) 7472 1024 (by decide)
    m5b_34ab_od5_g0_boxes rfl m5b_34ab_od5_g0_ok

private theorem m5b_34ab_od6_g0_0 :
    m5b_34ab_odBoxOk 6
      ⟨7631, 7671, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od6_g0_1 :
    m5b_34ab_odBoxOk 6
      ⟨7671, 7711, 1024, 41, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od6_g0_2 :
    m5b_34ab_odBoxOk 6
      ⟨7711, 7731, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od6_g0_3 :
    m5b_34ab_odBoxOk 6
      ⟨7731, 7751, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od6_g0_4 :
    m5b_34ab_odBoxOk 6
      ⟨7751, 7771, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ab_od6_g0_5 :
    m5b_34ab_odBoxOk 6
      ⟨7771, 7791, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_34ab_od6_g0_boxes : List OddFastBox :=
  [⟨7631, 7671, 1024, 41, 12, 1, true⟩, ⟨7671, 7711, 1024, 41, 14, 1, true⟩,
   ⟨7711, 7731, 1024, 41, 11, 1, false⟩, ⟨7731, 7751, 1024, 41, 11, 1, false⟩,
   ⟨7751, 7771, 1024, 41, 10, 1, false⟩, ⟨7771, 7791, 1024, 41, 10, 1, false⟩]
private theorem m5b_34ab_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_34ab_pPos m5b_34ab_pNeg m5b_34ab_pPosCol m5b_34ab_pNegCol
      2045 2048 5280 5290 4000 6 48 1 7791 1024 7631 1024 m5b_34ab_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_34ab_od6_g0_5 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_34ab_od6_g0 :
    OnRect 2045 2048 5280 5290 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_34ab_alpha 48 1 6
        7631 1024 7791 1024) :=
  m5b_34ab_gOddSeg 6 7631 1024 (by decide) 7791 1024 (by decide)
    m5b_34ab_od6_g0_boxes rfl m5b_34ab_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
