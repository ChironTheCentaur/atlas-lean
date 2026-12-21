/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405aaCore

/-!
# Tile-level gap boxes for `b4_05aa` (windows the parent `pcp072` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b4_05aa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b4_05aa_m11 b4_05aa_m12 b4_05aa_m22
      b4_05aa_m11Col b4_05aa_m12Col b4_05aa_m22Col
      b4_05aa_hsI b4_05aa_hσI b4_05aa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5177 13450 13475 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b4_05aa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b4_05aa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b4_05aa_m11 b4_05aa_m12 b4_05aa_m22
    b4_05aa_m11Col b4_05aa_m12Col b4_05aa_m22Col
    (by decide) (by decide) (by decide) b4_05aa_mat_ok
    b4_05aa_m11Col_ok b4_05aa_m12Col_ok b4_05aa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b4_05aa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b4_05aa_pPos b4_05aa_pNeg
      b4_05aa_pPosCol b4_05aa_pNegCol
      5170 5177 13450 13475 10000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5177 13450 13475 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_05aa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b4_05aa_δ0I.Mem s35_scale
      (((13450 + 13475 - (5170 + 5177) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b4_05aa_hδI.Mem s35_scale
      (((13475 - 13450 + (5177 - 5170) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b4_05aa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b4_05aa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b4_05aa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b4_05aa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b4_05aa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b4_05aa_psi_ok
    b4_05aa_pPosCol_ok b4_05aa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b4_05aa_od0_g0_0 :
    b4_05aa_odBoxOk 0
      ⟨192, 195, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def b4_05aa_od0_g0_boxes : List OddFastBox :=
  [⟨192, 195, 64, 45, 11, 1, false⟩]
private theorem b4_05aa_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_05aa_pPos b4_05aa_pNeg b4_05aa_pPosCol b4_05aa_pNegCol
      5170 5177 13450 13475 10000 0 48 1 195 64 192 64 b4_05aa_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b4_05aa_od0_g0 :
    OnRect 5170 5177 13450 13475 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_05aa_alpha 48 1 0
        192 64 195 64) :=
  b4_05aa_gOddSeg 0 192 64 (by decide) 195 64 (by decide)
    b4_05aa_od0_g0_boxes rfl b4_05aa_od0_g0_ok

private theorem b4_05aa_od1_g0_0 :
    b4_05aa_odBoxOk 1
      ⟨128, 129, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private def b4_05aa_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 12, 1, true⟩]
private theorem b4_05aa_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_05aa_pPos b4_05aa_pNeg b4_05aa_pPosCol b4_05aa_pNegCol
      5170 5177 13450 13475 10000 1 48 1 129 64 128 64 b4_05aa_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b4_05aa_od1_g0 :
    OnRect 5170 5177 13450 13475 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_05aa_alpha 48 1 1
        128 64 129 64) :=
  b4_05aa_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    b4_05aa_od1_g0_boxes rfl b4_05aa_od1_g0_ok

private theorem b4_05aa_od2_g0_0 :
    b4_05aa_odBoxOk 2
      ⟨3323, 3387, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_1 :
    b4_05aa_odBoxOk 2
      ⟨3387, 3451, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_2 :
    b4_05aa_odBoxOk 2
      ⟨3451, 3515, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_3 :
    b4_05aa_odBoxOk 2
      ⟨3515, 3579, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_4 :
    b4_05aa_odBoxOk 2
      ⟨3579, 3611, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_5 :
    b4_05aa_odBoxOk 2
      ⟨3611, 3643, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_6 :
    b4_05aa_odBoxOk 2
      ⟨3643, 3675, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_7 :
    b4_05aa_odBoxOk 2
      ⟨3675, 3707, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_8 :
    b4_05aa_odBoxOk 2
      ⟨3707, 3739, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_9 :
    b4_05aa_odBoxOk 2
      ⟨3739, 3771, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_10 :
    b4_05aa_odBoxOk 2
      ⟨3771, 3803, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_11 :
    b4_05aa_odBoxOk 2
      ⟨3803, 3835, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_12 :
    b4_05aa_odBoxOk 2
      ⟨3835, 3867, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_13 :
    b4_05aa_odBoxOk 2
      ⟨3867, 3899, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_14 :
    b4_05aa_odBoxOk 2
      ⟨3899, 3931, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_15 :
    b4_05aa_odBoxOk 2
      ⟨3931, 3963, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_16 :
    b4_05aa_odBoxOk 2
      ⟨3963, 3995, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_17 :
    b4_05aa_odBoxOk 2
      ⟨3995, 4027, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_18 :
    b4_05aa_odBoxOk 2
      ⟨4027, 4059, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_19 :
    b4_05aa_odBoxOk 2
      ⟨4059, 4091, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_20 :
    b4_05aa_odBoxOk 2
      ⟨4091, 4123, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_21 :
    b4_05aa_odBoxOk 2
      ⟨4123, 4155, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_22 :
    b4_05aa_odBoxOk 2
      ⟨4155, 4187, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_23 :
    b4_05aa_odBoxOk 2
      ⟨4187, 4219, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_24 :
    b4_05aa_odBoxOk 2
      ⟨4219, 4251, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_25 :
    b4_05aa_odBoxOk 2
      ⟨4251, 4283, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_26 :
    b4_05aa_odBoxOk 2
      ⟨4283, 4315, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_27 :
    b4_05aa_odBoxOk 2
      ⟨4315, 4347, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_28 :
    b4_05aa_odBoxOk 2
      ⟨4347, 4379, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_29 :
    b4_05aa_odBoxOk 2
      ⟨4379, 4411, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_30 :
    b4_05aa_odBoxOk 2
      ⟨4411, 4443, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_31 :
    b4_05aa_odBoxOk 2
      ⟨4443, 4475, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_32 :
    b4_05aa_odBoxOk 2
      ⟨4475, 4507, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_33 :
    b4_05aa_odBoxOk 2
      ⟨4507, 4539, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_34 :
    b4_05aa_odBoxOk 2
      ⟨4539, 4571, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_35 :
    b4_05aa_odBoxOk 2
      ⟨4571, 4603, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_36 :
    b4_05aa_odBoxOk 2
      ⟨4603, 4635, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_37 :
    b4_05aa_odBoxOk 2
      ⟨4635, 4667, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_38 :
    b4_05aa_odBoxOk 2
      ⟨4667, 4699, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_39 :
    b4_05aa_odBoxOk 2
      ⟨4699, 4731, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_40 :
    b4_05aa_odBoxOk 2
      ⟨4731, 4763, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_41 :
    b4_05aa_odBoxOk 2
      ⟨4763, 4795, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_42 :
    b4_05aa_odBoxOk 2
      ⟨4795, 4827, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_43 :
    b4_05aa_odBoxOk 2
      ⟨4827, 4859, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_44 :
    b4_05aa_odBoxOk 2
      ⟨4859, 4891, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_45 :
    b4_05aa_odBoxOk 2
      ⟨4891, 4923, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_46 :
    b4_05aa_odBoxOk 2
      ⟨4923, 4955, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_47 :
    b4_05aa_odBoxOk 2
      ⟨4955, 4987, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_48 :
    b4_05aa_odBoxOk 2
      ⟨4987, 5019, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_49 :
    b4_05aa_odBoxOk 2
      ⟨5019, 5051, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_50 :
    b4_05aa_odBoxOk 2
      ⟨5051, 5083, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_51 :
    b4_05aa_odBoxOk 2
      ⟨5083, 5115, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_52 :
    b4_05aa_odBoxOk 2
      ⟨5115, 5147, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_53 :
    b4_05aa_odBoxOk 2
      ⟨5147, 5179, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_54 :
    b4_05aa_odBoxOk 2
      ⟨5179, 5211, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_55 :
    b4_05aa_odBoxOk 2
      ⟨5211, 5243, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_56 :
    b4_05aa_odBoxOk 2
      ⟨5243, 5275, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_57 :
    b4_05aa_odBoxOk 2
      ⟨5275, 5307, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_58 :
    b4_05aa_odBoxOk 2
      ⟨5307, 5339, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_59 :
    b4_05aa_odBoxOk 2
      ⟨5339, 5371, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_60 :
    b4_05aa_odBoxOk 2
      ⟨5371, 5435, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_61 :
    b4_05aa_odBoxOk 2
      ⟨5435, 5475, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od2_g0_62 :
    b4_05aa_odBoxOk 2
      ⟨5475, 5515, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private def b4_05aa_od2_g0_boxes : List OddFastBox :=
  [⟨3323, 3387, 1024, 45, 11, 1, true⟩, ⟨3387, 3451, 1024, 45, 12, 1, true⟩,
   ⟨3451, 3515, 1024, 45, 13, 1, true⟩, ⟨3515, 3579, 1024, 45, 15, 1, true⟩,
   ⟨3579, 3611, 1024, 45, 11, 1, true⟩, ⟨3611, 3643, 1024, 45, 12, 1, false⟩,
   ⟨3643, 3675, 1024, 45, 12, 1, false⟩, ⟨3675, 3707, 1024, 45, 12, 1, false⟩,
   ⟨3707, 3739, 1024, 45, 12, 1, false⟩, ⟨3739, 3771, 1024, 45, 12, 1, false⟩,
   ⟨3771, 3803, 1024, 45, 12, 1, false⟩, ⟨3803, 3835, 1024, 45, 11, 1, false⟩,
   ⟨3835, 3867, 1024, 45, 11, 1, false⟩, ⟨3867, 3899, 1024, 45, 11, 1, false⟩,
   ⟨3899, 3931, 1024, 45, 11, 1, false⟩, ⟨3931, 3963, 1024, 45, 11, 1, false⟩,
   ⟨3963, 3995, 1024, 45, 11, 1, false⟩, ⟨3995, 4027, 1024, 45, 11, 1, false⟩,
   ⟨4027, 4059, 1024, 45, 11, 1, false⟩, ⟨4059, 4091, 1024, 45, 11, 1, false⟩,
   ⟨4091, 4123, 1024, 45, 11, 1, false⟩, ⟨4123, 4155, 1024, 44, 11, 1, false⟩,
   ⟨4155, 4187, 1024, 44, 11, 1, false⟩, ⟨4187, 4219, 1024, 44, 11, 1, false⟩,
   ⟨4219, 4251, 1024, 44, 11, 1, false⟩, ⟨4251, 4283, 1024, 44, 11, 1, false⟩,
   ⟨4283, 4315, 1024, 44, 11, 1, false⟩, ⟨4315, 4347, 1024, 44, 11, 1, false⟩,
   ⟨4347, 4379, 1024, 44, 11, 1, false⟩, ⟨4379, 4411, 1024, 44, 11, 1, false⟩,
   ⟨4411, 4443, 1024, 44, 11, 1, false⟩, ⟨4443, 4475, 1024, 44, 11, 1, false⟩,
   ⟨4475, 4507, 1024, 44, 11, 1, false⟩, ⟨4507, 4539, 1024, 44, 11, 1, false⟩,
   ⟨4539, 4571, 1024, 44, 11, 1, false⟩, ⟨4571, 4603, 1024, 44, 11, 1, false⟩,
   ⟨4603, 4635, 1024, 44, 11, 1, false⟩, ⟨4635, 4667, 1024, 44, 11, 1, false⟩,
   ⟨4667, 4699, 1024, 44, 11, 1, false⟩, ⟨4699, 4731, 1024, 44, 11, 1, false⟩,
   ⟨4731, 4763, 1024, 44, 11, 1, false⟩, ⟨4763, 4795, 1024, 44, 11, 1, false⟩,
   ⟨4795, 4827, 1024, 44, 11, 1, false⟩, ⟨4827, 4859, 1024, 44, 11, 1, false⟩,
   ⟨4859, 4891, 1024, 44, 11, 1, false⟩, ⟨4891, 4923, 1024, 44, 11, 1, false⟩,
   ⟨4923, 4955, 1024, 44, 11, 1, false⟩, ⟨4955, 4987, 1024, 44, 11, 1, false⟩,
   ⟨4987, 5019, 1024, 44, 11, 1, false⟩, ⟨5019, 5051, 1024, 44, 11, 1, false⟩,
   ⟨5051, 5083, 1024, 44, 11, 1, false⟩, ⟨5083, 5115, 1024, 44, 10, 1, false⟩,
   ⟨5115, 5147, 1024, 44, 10, 1, false⟩, ⟨5147, 5179, 1024, 43, 10, 1, false⟩,
   ⟨5179, 5211, 1024, 43, 10, 1, false⟩, ⟨5211, 5243, 1024, 43, 10, 1, false⟩,
   ⟨5243, 5275, 1024, 43, 10, 1, false⟩, ⟨5275, 5307, 1024, 43, 10, 1, false⟩,
   ⟨5307, 5339, 1024, 43, 9, 1, false⟩, ⟨5339, 5371, 1024, 43, 9, 1, false⟩,
   ⟨5371, 5435, 1024, 43, 13, 1, false⟩, ⟨5435, 5475, 1024, 43, 9, 1, false⟩,
   ⟨5475, 5515, 1024, 43, 9, 1, false⟩]
private theorem b4_05aa_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_05aa_pPos b4_05aa_pNeg b4_05aa_pPosCol b4_05aa_pNegCol
      5170 5177 13450 13475 10000 2 48 1 5515 1024 3323 1024 b4_05aa_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od2_g0_62 <|
  checkOddSegFast_nil (by decide)

private theorem b4_05aa_od2_g0 :
    OnRect 5170 5177 13450 13475 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_05aa_alpha 48 1 2
        3323 1024 5515 1024) :=
  b4_05aa_gOddSeg 2 3323 1024 (by decide) 5515 1024 (by decide)
    b4_05aa_od2_g0_boxes rfl b4_05aa_od2_g0_ok

private theorem b4_05aa_od3_g0_0 :
    b4_05aa_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_1 :
    b4_05aa_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_2 :
    b4_05aa_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_3 :
    b4_05aa_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_4 :
    b4_05aa_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_5 :
    b4_05aa_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_6 :
    b4_05aa_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_7 :
    b4_05aa_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_8 :
    b4_05aa_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_9 :
    b4_05aa_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_10 :
    b4_05aa_odBoxOk 3
      ⟨138, 139, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_11 :
    b4_05aa_odBoxOk 3
      ⟨139, 140, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_12 :
    b4_05aa_odBoxOk 3
      ⟨140, 141, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_13 :
    b4_05aa_odBoxOk 3
      ⟨141, 142, 32, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_14 :
    b4_05aa_odBoxOk 3
      ⟨142, 143, 32, 44, 18, 4, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_15 :
    b4_05aa_odBoxOk 3
      ⟨143, 144, 32, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_16 :
    b4_05aa_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_17 :
    b4_05aa_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_18 :
    b4_05aa_odBoxOk 3
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_19 :
    b4_05aa_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_20 :
    b4_05aa_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_21 :
    b4_05aa_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_22 :
    b4_05aa_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_23 :
    b4_05aa_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_24 :
    b4_05aa_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_25 :
    b4_05aa_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_26 :
    b4_05aa_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_27 :
    b4_05aa_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_28 :
    b4_05aa_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_29 :
    b4_05aa_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_30 :
    b4_05aa_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_31 :
    b4_05aa_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_32 :
    b4_05aa_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_33 :
    b4_05aa_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_34 :
    b4_05aa_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_35 :
    b4_05aa_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_36 :
    b4_05aa_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_37 :
    b4_05aa_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_38 :
    b4_05aa_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_39 :
    b4_05aa_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_40 :
    b4_05aa_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_41 :
    b4_05aa_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_42 :
    b4_05aa_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_43 :
    b4_05aa_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_44 :
    b4_05aa_odBoxOk 3
      ⟨158, 159, 32, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_45 :
    b4_05aa_odBoxOk 3
      ⟨159, 160, 32, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_46 :
    b4_05aa_odBoxOk 3
      ⟨160, 161, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_47 :
    b4_05aa_odBoxOk 3
      ⟨161, 162, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_48 :
    b4_05aa_odBoxOk 3
      ⟨162, 163, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_49 :
    b4_05aa_odBoxOk 3
      ⟨163, 164, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_50 :
    b4_05aa_odBoxOk 3
      ⟨164, 165, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_51 :
    b4_05aa_odBoxOk 3
      ⟨165, 166, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_52 :
    b4_05aa_odBoxOk 3
      ⟨166, 167, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_53 :
    b4_05aa_odBoxOk 3
      ⟨167, 168, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_54 :
    b4_05aa_odBoxOk 3
      ⟨168, 169, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_55 :
    b4_05aa_odBoxOk 3
      ⟨169, 170, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_56 :
    b4_05aa_odBoxOk 3
      ⟨170, 171, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_57 :
    b4_05aa_odBoxOk 3
      ⟨171, 172, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_58 :
    b4_05aa_odBoxOk 3
      ⟨172, 173, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_59 :
    b4_05aa_odBoxOk 3
      ⟨173, 174, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_60 :
    b4_05aa_odBoxOk 3
      ⟨174, 175, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_61 :
    b4_05aa_odBoxOk 3
      ⟨175, 176, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_62 :
    b4_05aa_odBoxOk 3
      ⟨176, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_63 :
    b4_05aa_odBoxOk 3
      ⟨177, 179, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_64 :
    b4_05aa_odBoxOk 3
      ⟨179, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_65 :
    b4_05aa_odBoxOk 3
      ⟨362, 365, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od3_g0_66 :
    b4_05aa_odBoxOk 3
      ⟨365, 368, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def b4_05aa_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 12, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 13, 1, true⟩,
   ⟨136, 137, 32, 44, 14, 1, true⟩, ⟨137, 138, 32, 44, 14, 1, true⟩,
   ⟨138, 139, 32, 44, 15, 1, true⟩, ⟨139, 140, 32, 44, 16, 1, true⟩,
   ⟨140, 141, 32, 44, 15, 4, true⟩, ⟨141, 142, 32, 44, 16, 4, true⟩,
   ⟨142, 143, 32, 44, 18, 4, true⟩, ⟨143, 144, 32, 44, 16, 4, true⟩,
   ⟨288, 289, 64, 44, 13, 1, false⟩, ⟨289, 290, 64, 44, 13, 1, false⟩,
   ⟨290, 291, 64, 44, 13, 1, false⟩, ⟨291, 292, 64, 44, 13, 1, false⟩,
   ⟨292, 293, 64, 44, 13, 1, false⟩, ⟨293, 294, 64, 44, 12, 1, false⟩,
   ⟨294, 295, 64, 44, 12, 1, false⟩, ⟨295, 296, 64, 44, 12, 1, false⟩,
   ⟨296, 297, 64, 44, 12, 1, false⟩, ⟨297, 298, 64, 44, 12, 1, false⟩,
   ⟨298, 299, 64, 44, 12, 1, false⟩, ⟨299, 300, 64, 44, 12, 1, false⟩,
   ⟨300, 301, 64, 44, 12, 1, false⟩, ⟨301, 302, 64, 44, 12, 1, false⟩,
   ⟨302, 303, 64, 44, 12, 1, false⟩, ⟨303, 304, 64, 44, 12, 1, false⟩,
   ⟨304, 305, 64, 44, 12, 1, false⟩, ⟨305, 306, 64, 44, 12, 1, false⟩,
   ⟨306, 307, 64, 44, 12, 1, false⟩, ⟨307, 308, 64, 44, 12, 1, false⟩,
   ⟨308, 309, 64, 44, 12, 1, false⟩, ⟨309, 310, 64, 44, 12, 1, false⟩,
   ⟨310, 311, 64, 44, 12, 1, false⟩, ⟨311, 312, 64, 44, 12, 1, false⟩,
   ⟨312, 313, 64, 44, 12, 1, false⟩, ⟨313, 314, 64, 44, 12, 1, false⟩,
   ⟨314, 315, 64, 44, 12, 1, false⟩, ⟨315, 316, 64, 44, 12, 1, false⟩,
   ⟨158, 159, 32, 44, 15, 1, false⟩, ⟨159, 160, 32, 44, 15, 1, false⟩,
   ⟨160, 161, 32, 43, 14, 1, false⟩, ⟨161, 162, 32, 43, 14, 1, false⟩,
   ⟨162, 163, 32, 43, 14, 1, false⟩, ⟨163, 164, 32, 43, 13, 1, false⟩,
   ⟨164, 165, 32, 43, 13, 1, false⟩, ⟨165, 166, 32, 43, 12, 1, false⟩,
   ⟨166, 167, 32, 43, 12, 1, false⟩, ⟨167, 168, 32, 43, 12, 1, false⟩,
   ⟨168, 169, 32, 43, 12, 1, false⟩, ⟨169, 170, 32, 43, 12, 1, false⟩,
   ⟨170, 171, 32, 43, 11, 1, false⟩, ⟨171, 172, 32, 43, 11, 1, false⟩,
   ⟨172, 173, 32, 43, 11, 1, false⟩, ⟨173, 174, 32, 43, 11, 1, false⟩,
   ⟨174, 175, 32, 43, 10, 1, false⟩, ⟨175, 176, 32, 43, 10, 1, false⟩,
   ⟨176, 177, 32, 43, 10, 1, false⟩, ⟨177, 179, 32, 43, 12, 1, false⟩,
   ⟨179, 181, 32, 43, 11, 1, false⟩, ⟨362, 365, 64, 43, 10, 1, false⟩,
   ⟨365, 368, 64, 43, 10, 1, false⟩]
private theorem b4_05aa_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_05aa_pPos b4_05aa_pNeg b4_05aa_pPosCol b4_05aa_pNegCol
      5170 5177 13450 13475 10000 3 48 1 368 64 128 32 b4_05aa_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od3_g0_66 <|
  checkOddSegFast_nil (by decide)

private theorem b4_05aa_od3_g0 :
    OnRect 5170 5177 13450 13475 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_05aa_alpha 48 1 3
        128 32 368 64) :=
  b4_05aa_gOddSeg 3 128 32 (by decide) 368 64 (by decide)
    b4_05aa_od3_g0_boxes rfl b4_05aa_od3_g0_ok

private theorem b4_05aa_od4_g0_0 :
    b4_05aa_odBoxOk 4
      ⟨5985, 6021, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_1 :
    b4_05aa_odBoxOk 4
      ⟨6021, 6057, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_2 :
    b4_05aa_odBoxOk 4
      ⟨6057, 6093, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_3 :
    b4_05aa_odBoxOk 4
      ⟨6093, 6129, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_4 :
    b4_05aa_odBoxOk 4
      ⟨6129, 6147, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_5 :
    b4_05aa_odBoxOk 4
      ⟨6147, 6165, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_6 :
    b4_05aa_odBoxOk 4
      ⟨6165, 6183, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_7 :
    b4_05aa_odBoxOk 4
      ⟨6183, 6201, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_8 :
    b4_05aa_odBoxOk 4
      ⟨6201, 6219, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_9 :
    b4_05aa_odBoxOk 4
      ⟨6219, 6237, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_10 :
    b4_05aa_odBoxOk 4
      ⟨6237, 6255, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_11 :
    b4_05aa_odBoxOk 4
      ⟨6255, 6264, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_12 :
    b4_05aa_odBoxOk 4
      ⟨6264, 6273, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_13 :
    b4_05aa_odBoxOk 4
      ⟨6273, 6282, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_14 :
    b4_05aa_odBoxOk 4
      ⟨6282, 6291, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_15 :
    b4_05aa_odBoxOk 4
      ⟨6291, 6300, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_16 :
    b4_05aa_odBoxOk 4
      ⟨3150, 3159, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_17 :
    b4_05aa_odBoxOk 4
      ⟨3159, 3168, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_18 :
    b4_05aa_odBoxOk 4
      ⟨3168, 3177, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_19 :
    b4_05aa_odBoxOk 4
      ⟨3177, 3186, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_20 :
    b4_05aa_odBoxOk 4
      ⟨3186, 3195, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_21 :
    b4_05aa_odBoxOk 4
      ⟨3195, 3204, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_22 :
    b4_05aa_odBoxOk 4
      ⟨3204, 3213, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_23 :
    b4_05aa_odBoxOk 4
      ⟨3213, 3222, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_24 :
    b4_05aa_odBoxOk 4
      ⟨1611, 1620, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_25 :
    b4_05aa_odBoxOk 4
      ⟨1620, 1629, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od4_g0_26 :
    b4_05aa_odBoxOk 4
      ⟨6516, 6561, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def b4_05aa_od4_g0_boxes : List OddFastBox :=
  [⟨5985, 6021, 1024, 43, 10, 1, false⟩, ⟨6021, 6057, 1024, 43, 11, 1, false⟩,
   ⟨6057, 6093, 1024, 43, 11, 1, false⟩, ⟨6093, 6129, 1024, 43, 13, 1, false⟩,
   ⟨6129, 6147, 1024, 43, 11, 1, false⟩, ⟨6147, 6165, 1024, 42, 11, 1, false⟩,
   ⟨6165, 6183, 1024, 42, 11, 1, false⟩, ⟨6183, 6201, 1024, 42, 11, 1, false⟩,
   ⟨6201, 6219, 1024, 42, 12, 1, false⟩, ⟨6219, 6237, 1024, 42, 13, 1, false⟩,
   ⟨6237, 6255, 1024, 42, 14, 1, false⟩, ⟨6255, 6264, 1024, 42, 12, 1, false⟩,
   ⟨6264, 6273, 1024, 42, 12, 1, false⟩, ⟨6273, 6282, 1024, 42, 12, 1, false⟩,
   ⟨6282, 6291, 1024, 42, 12, 1, false⟩, ⟨6291, 6300, 1024, 42, 12, 1, false⟩,
   ⟨3150, 3159, 512, 42, 14, 1, false⟩, ⟨3159, 3168, 512, 42, 13, 1, false⟩,
   ⟨3168, 3177, 512, 42, 12, 1, false⟩, ⟨3177, 3186, 512, 42, 11, 1, false⟩,
   ⟨3186, 3195, 512, 42, 11, 1, false⟩, ⟨3195, 3204, 512, 42, 11, 1, false⟩,
   ⟨3204, 3213, 512, 42, 11, 1, false⟩, ⟨3213, 3222, 512, 42, 10, 1, false⟩,
   ⟨1611, 1620, 256, 42, 12, 1, false⟩, ⟨1620, 1629, 256, 42, 11, 1, false⟩,
   ⟨6516, 6561, 1024, 42, 12, 1, false⟩]
private theorem b4_05aa_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_05aa_pPos b4_05aa_pNeg b4_05aa_pPosCol b4_05aa_pNegCol
      5170 5177 13450 13475 10000 4 48 1 6561 1024 5985 1024 b4_05aa_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od4_g0_26 <|
  checkOddSegFast_nil (by decide)

private theorem b4_05aa_od4_g0 :
    OnRect 5170 5177 13450 13475 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_05aa_alpha 48 1 4
        5985 1024 6561 1024) :=
  b4_05aa_gOddSeg 4 5985 1024 (by decide) 6561 1024 (by decide)
    b4_05aa_od4_g0_boxes rfl b4_05aa_od4_g0_ok

private theorem b4_05aa_od5_g0_0 :
    b4_05aa_odBoxOk 5
      ⟨6393, 6425, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_1 :
    b4_05aa_odBoxOk 5
      ⟨6425, 6457, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_2 :
    b4_05aa_odBoxOk 5
      ⟨6457, 6489, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_3 :
    b4_05aa_odBoxOk 5
      ⟨6489, 6521, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_4 :
    b4_05aa_odBoxOk 5
      ⟨6521, 6553, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_5 :
    b4_05aa_odBoxOk 5
      ⟨6553, 6585, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_6 :
    b4_05aa_odBoxOk 5
      ⟨6585, 6617, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_7 :
    b4_05aa_odBoxOk 5
      ⟨6617, 6649, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_8 :
    b4_05aa_odBoxOk 5
      ⟨6649, 6681, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_9 :
    b4_05aa_odBoxOk 5
      ⟨6681, 6713, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_10 :
    b4_05aa_odBoxOk 5
      ⟨6713, 6745, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_11 :
    b4_05aa_odBoxOk 5
      ⟨6745, 6777, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_12 :
    b4_05aa_odBoxOk 5
      ⟨6777, 6809, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_13 :
    b4_05aa_odBoxOk 5
      ⟨6809, 6841, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_14 :
    b4_05aa_odBoxOk 5
      ⟨6841, 6873, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_15 :
    b4_05aa_odBoxOk 5
      ⟨6873, 6905, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_16 :
    b4_05aa_odBoxOk 5
      ⟨6905, 6937, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_17 :
    b4_05aa_odBoxOk 5
      ⟨6937, 6969, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_18 :
    b4_05aa_odBoxOk 5
      ⟨6969, 7001, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_19 :
    b4_05aa_odBoxOk 5
      ⟨7001, 7033, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_20 :
    b4_05aa_odBoxOk 5
      ⟨7033, 7065, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_21 :
    b4_05aa_odBoxOk 5
      ⟨7065, 7097, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_22 :
    b4_05aa_odBoxOk 5
      ⟨7097, 7129, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_23 :
    b4_05aa_odBoxOk 5
      ⟨7129, 7161, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_24 :
    b4_05aa_odBoxOk 5
      ⟨7161, 7193, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_25 :
    b4_05aa_odBoxOk 5
      ⟨7193, 7225, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_26 :
    b4_05aa_odBoxOk 5
      ⟨7225, 7257, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_27 :
    b4_05aa_odBoxOk 5
      ⟨7257, 7289, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_28 :
    b4_05aa_odBoxOk 5
      ⟨7289, 7321, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_29 :
    b4_05aa_odBoxOk 5
      ⟨7321, 7353, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_30 :
    b4_05aa_odBoxOk 5
      ⟨7353, 7385, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_31 :
    b4_05aa_odBoxOk 5
      ⟨7385, 7417, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_32 :
    b4_05aa_odBoxOk 5
      ⟨7417, 7449, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_33 :
    b4_05aa_odBoxOk 5
      ⟨7449, 7481, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_34 :
    b4_05aa_odBoxOk 5
      ⟨7481, 7513, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_35 :
    b4_05aa_odBoxOk 5
      ⟨7513, 7545, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_36 :
    b4_05aa_odBoxOk 5
      ⟨7545, 7577, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_37 :
    b4_05aa_odBoxOk 5
      ⟨7577, 7609, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_38 :
    b4_05aa_odBoxOk 5
      ⟨7609, 7641, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_39 :
    b4_05aa_odBoxOk 5
      ⟨7641, 7673, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_40 :
    b4_05aa_odBoxOk 5
      ⟨7673, 7705, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_41 :
    b4_05aa_odBoxOk 5
      ⟨7705, 7737, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_42 :
    b4_05aa_odBoxOk 5
      ⟨7737, 7769, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od5_g0_43 :
    b4_05aa_odBoxOk 5
      ⟨7769, 7817, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def b4_05aa_od5_g0_boxes : List OddFastBox :=
  [⟨6393, 6425, 1024, 42, 10, 1, true⟩, ⟨6425, 6457, 1024, 42, 10, 1, true⟩,
   ⟨6457, 6489, 1024, 42, 11, 1, true⟩, ⟨6489, 6521, 1024, 42, 11, 1, true⟩,
   ⟨6521, 6553, 1024, 42, 11, 1, true⟩, ⟨6553, 6585, 1024, 42, 11, 1, true⟩,
   ⟨6585, 6617, 1024, 42, 11, 1, true⟩, ⟨6617, 6649, 1024, 42, 11, 1, true⟩,
   ⟨6649, 6681, 1024, 42, 11, 1, true⟩, ⟨6681, 6713, 1024, 42, 12, 1, false⟩,
   ⟨6713, 6745, 1024, 42, 12, 1, false⟩, ⟨6745, 6777, 1024, 42, 12, 1, false⟩,
   ⟨6777, 6809, 1024, 42, 11, 1, false⟩, ⟨6809, 6841, 1024, 42, 11, 1, false⟩,
   ⟨6841, 6873, 1024, 42, 11, 1, false⟩, ⟨6873, 6905, 1024, 42, 11, 1, false⟩,
   ⟨6905, 6937, 1024, 42, 11, 1, false⟩, ⟨6937, 6969, 1024, 42, 11, 1, false⟩,
   ⟨6969, 7001, 1024, 42, 11, 1, false⟩, ⟨7001, 7033, 1024, 42, 11, 1, false⟩,
   ⟨7033, 7065, 1024, 42, 11, 1, false⟩, ⟨7065, 7097, 1024, 42, 11, 1, false⟩,
   ⟨7097, 7129, 1024, 42, 11, 1, false⟩, ⟨7129, 7161, 1024, 42, 11, 1, false⟩,
   ⟨7161, 7193, 1024, 42, 11, 1, false⟩, ⟨7193, 7225, 1024, 41, 11, 1, false⟩,
   ⟨7225, 7257, 1024, 41, 11, 1, false⟩, ⟨7257, 7289, 1024, 41, 11, 1, false⟩,
   ⟨7289, 7321, 1024, 41, 11, 1, false⟩, ⟨7321, 7353, 1024, 41, 11, 1, false⟩,
   ⟨7353, 7385, 1024, 41, 11, 1, false⟩, ⟨7385, 7417, 1024, 41, 11, 1, false⟩,
   ⟨7417, 7449, 1024, 41, 11, 1, false⟩, ⟨7449, 7481, 1024, 41, 11, 1, false⟩,
   ⟨7481, 7513, 1024, 41, 11, 1, false⟩, ⟨7513, 7545, 1024, 41, 11, 1, false⟩,
   ⟨7545, 7577, 1024, 41, 11, 1, false⟩, ⟨7577, 7609, 1024, 41, 10, 1, false⟩,
   ⟨7609, 7641, 1024, 41, 10, 1, false⟩, ⟨7641, 7673, 1024, 41, 10, 1, false⟩,
   ⟨7673, 7705, 1024, 41, 10, 1, false⟩, ⟨7705, 7737, 1024, 41, 10, 1, false⟩,
   ⟨7737, 7769, 1024, 41, 10, 1, false⟩, ⟨7769, 7817, 1024, 41, 11, 1, false⟩]
private theorem b4_05aa_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_05aa_pPos b4_05aa_pNeg b4_05aa_pPosCol b4_05aa_pNegCol
      5170 5177 13450 13475 10000 5 48 1 7817 1024 6393 1024 b4_05aa_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od5_g0_43 <|
  checkOddSegFast_nil (by decide)

private theorem b4_05aa_od5_g0 :
    OnRect 5170 5177 13450 13475 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_05aa_alpha 48 1 5
        6393 1024 7817 1024) :=
  b4_05aa_gOddSeg 5 6393 1024 (by decide) 7817 1024 (by decide)
    b4_05aa_od5_g0_boxes rfl b4_05aa_od5_g0_ok

private theorem b4_05aa_od6_g0_0 :
    b4_05aa_odBoxOk 6
      ⟨1923, 1928, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od6_g0_1 :
    b4_05aa_odBoxOk 6
      ⟨1928, 1933, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od6_g0_2 :
    b4_05aa_odBoxOk 6
      ⟨1933, 1938, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od6_g0_3 :
    b4_05aa_odBoxOk 6
      ⟨1938, 1943, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od6_g0_4 :
    b4_05aa_odBoxOk 6
      ⟨1943, 1948, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od6_g0_5 :
    b4_05aa_odBoxOk 6
      ⟨1948, 1953, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od6_g0_6 :
    b4_05aa_odBoxOk 6
      ⟨1953, 1958, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05aa_od6_g0_7 :
    b4_05aa_odBoxOk 6
      ⟨1958, 1963, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private def b4_05aa_od6_g0_boxes : List OddFastBox :=
  [⟨1923, 1928, 256, 41, 10, 1, false⟩, ⟨1928, 1933, 256, 41, 10, 1, false⟩,
   ⟨1933, 1938, 256, 41, 10, 1, false⟩, ⟨1938, 1943, 256, 41, 10, 1, false⟩,
   ⟨1943, 1948, 256, 41, 10, 1, false⟩, ⟨1948, 1953, 256, 41, 10, 1, false⟩,
   ⟨1953, 1958, 256, 41, 10, 1, false⟩, ⟨1958, 1963, 256, 41, 9, 1, false⟩]
private theorem b4_05aa_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_05aa_pPos b4_05aa_pNeg b4_05aa_pPosCol b4_05aa_pNegCol
      5170 5177 13450 13475 10000 6 48 1 1963 256 1923 256 b4_05aa_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od6_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b4_05aa_od6_g0 :
    OnRect 5170 5177 13450 13475 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_05aa_alpha 48 1 6
        1923 256 1963 256) :=
  b4_05aa_gOddSeg 6 1923 256 (by decide) 1963 256 (by decide)
    b4_05aa_od6_g0_boxes rfl b4_05aa_od6_g0_ok

private theorem b4_05aa_od7_g0_0 :
    b4_05aa_odBoxOk 7
      ⟨8697, 8737, 1024, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05aa_od7_g0_1 :
    b4_05aa_odBoxOk 7
      ⟨8737, 8777, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private def b4_05aa_od7_g0_boxes : List OddFastBox :=
  [⟨8697, 8737, 1024, 40, 11, 1, true⟩, ⟨8737, 8777, 1024, 40, 12, 1, false⟩]
private theorem b4_05aa_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_05aa_pPos b4_05aa_pNeg b4_05aa_pPosCol b4_05aa_pNegCol
      5170 5177 13450 13475 10000 7 48 1 8777 1024 8697 1024 b4_05aa_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_05aa_od7_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b4_05aa_od7_g0 :
    OnRect 5170 5177 13450 13475 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_05aa_alpha 48 1 7
        8697 1024 8777 1024) :=
  b4_05aa_gOddSeg 7 8697 1024 (by decide) 8777 1024 (by decide)
    b4_05aa_od7_g0_boxes rfl b4_05aa_od7_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
