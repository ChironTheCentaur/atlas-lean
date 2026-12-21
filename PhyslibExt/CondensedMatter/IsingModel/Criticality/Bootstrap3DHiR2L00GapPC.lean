/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00Core

/-!
# Tile-level gap boxes for `hr2l_00` (windows the parent `pcp051` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem hr2l_00_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2058 5478 5483 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 hr2l_00_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) hr2l_00_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
    hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
    (by decide) (by decide) (by decide) hr2l_00_mat_ok
    hr2l_00_m11Col_ok hr2l_00_m12Col_ok hr2l_00_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem hr2l_00_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I hr2l_00_pPos hr2l_00_pNeg
      hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2058 5478 5483 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 hr2l_00_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : hr2l_00_δ0I.Mem s35_scale
      (((5478 + 5483 - (2057 + 2058) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : hr2l_00_hδI.Mem s35_scale
      (((5483 - 5478 + (2058 - 2057) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    hr2l_00_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    hr2l_00_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst hr2l_00_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT hr2l_00_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) hr2l_00_alpha
    (by decide) (by decide) (by decide) hpmT hrpT hr2l_00_psi_ok
    hr2l_00_pPosCol_ok hr2l_00_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem hr2l_00_ev4_g0_0 :
    hr2l_00_evBoxOk 4
      ⟨640, 641, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_g0_1 :
    hr2l_00_evBoxOk 4
      ⟨641, 642, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private def hr2l_00_ev4_g0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 6, 1⟩, ⟨641, 642, 128, 22, 5, 1⟩]
private theorem hr2l_00_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      4 48 1 642 128 640 128 hr2l_00_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) hr2l_00_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) hr2l_00_ev4_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem hr2l_00_ev4_g0 :
    OnRect 2057 2058 5478 5483 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 hr2l_00_alpha 48 1 4
        640 128 642 128) :=
  hr2l_00_gEvenSeg 4 640 128 (by decide) 642 128 (by decide)
    hr2l_00_ev4_g0_boxes rfl hr2l_00_ev4_g0_ok

private theorem hr2l_00_ev6_g0_0 :
    hr2l_00_evBoxOk 6
      ⟨896, 897, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_g0_1 :
    hr2l_00_evBoxOk 6
      ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private def hr2l_00_ev6_g0_boxes : List EvenFastBox :=
  [⟨896, 897, 128, 21, 7, 1⟩, ⟨897, 898, 128, 21, 6, 1⟩]
private theorem hr2l_00_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      6 48 1 898 128 896 128 hr2l_00_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) hr2l_00_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) hr2l_00_ev6_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem hr2l_00_ev6_g0 :
    OnRect 2057 2058 5478 5483 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 hr2l_00_alpha 48 1 6
        896 128 898 128) :=
  hr2l_00_gEvenSeg 6 896 128 (by decide) 898 128 (by decide)
    hr2l_00_ev6_g0_boxes rfl hr2l_00_ev6_g0_ok

private theorem hr2l_00_od0_g0_0 :
    hr2l_00_odBoxOk 0
      ⟨1813, 1818, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_g0_1 :
    hr2l_00_odBoxOk 0
      ⟨1818, 1823, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_g0_2 :
    hr2l_00_odBoxOk 0
      ⟨1823, 1828, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_g0_3 :
    hr2l_00_odBoxOk 0
      ⟨1828, 1833, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def hr2l_00_od0_g0_boxes : List OddFastBox :=
  [⟨1813, 1818, 256, 41, 11, 1, false⟩, ⟨1818, 1823, 256, 41, 11, 1, false⟩,
   ⟨1823, 1828, 256, 41, 11, 1, false⟩, ⟨1828, 1833, 256, 41, 11, 1, false⟩]
private theorem hr2l_00_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 0 48 1 1833 256 1813 256 hr2l_00_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od0_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem hr2l_00_od0_g0 :
    OnRect 2057 2058 5478 5483 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 hr2l_00_alpha 48 1 0
        1813 256 1833 256) :=
  hr2l_00_gOddSeg 0 1813 256 (by decide) 1833 256 (by decide)
    hr2l_00_od0_g0_boxes rfl hr2l_00_od0_g0_ok

private theorem hr2l_00_od2_g0_0 :
    hr2l_00_odBoxOk 2
      ⟨3649, 3665, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_1 :
    hr2l_00_odBoxOk 2
      ⟨3665, 3681, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_2 :
    hr2l_00_odBoxOk 2
      ⟨3681, 3697, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_3 :
    hr2l_00_odBoxOk 2
      ⟨3697, 3713, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_4 :
    hr2l_00_odBoxOk 2
      ⟨3713, 3729, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_5 :
    hr2l_00_odBoxOk 2
      ⟨3729, 3745, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_6 :
    hr2l_00_odBoxOk 2
      ⟨3745, 3761, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_7 :
    hr2l_00_odBoxOk 2
      ⟨3761, 3777, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_8 :
    hr2l_00_odBoxOk 2
      ⟨3777, 3793, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_9 :
    hr2l_00_odBoxOk 2
      ⟨3793, 3809, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_10 :
    hr2l_00_odBoxOk 2
      ⟨3809, 3825, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_11 :
    hr2l_00_odBoxOk 2
      ⟨3825, 3833, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_12 :
    hr2l_00_odBoxOk 2
      ⟨3833, 3841, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_13 :
    hr2l_00_odBoxOk 2
      ⟨3841, 3849, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_14 :
    hr2l_00_odBoxOk 2
      ⟨3849, 3857, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_15 :
    hr2l_00_odBoxOk 2
      ⟨3857, 3865, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_16 :
    hr2l_00_odBoxOk 2
      ⟨3865, 3873, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_17 :
    hr2l_00_odBoxOk 2
      ⟨3873, 3889, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_18 :
    hr2l_00_odBoxOk 2
      ⟨3889, 3905, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_19 :
    hr2l_00_odBoxOk 2
      ⟨3905, 3921, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_20 :
    hr2l_00_odBoxOk 2
      ⟨3921, 3937, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_21 :
    hr2l_00_odBoxOk 2
      ⟨3937, 3953, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_22 :
    hr2l_00_odBoxOk 2
      ⟨3953, 3969, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_23 :
    hr2l_00_odBoxOk 2
      ⟨3969, 3985, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_24 :
    hr2l_00_odBoxOk 2
      ⟨3985, 4001, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_25 :
    hr2l_00_odBoxOk 2
      ⟨4001, 4017, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_26 :
    hr2l_00_odBoxOk 2
      ⟨4017, 4033, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_27 :
    hr2l_00_odBoxOk 2
      ⟨4033, 4049, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_28 :
    hr2l_00_odBoxOk 2
      ⟨4049, 4065, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_29 :
    hr2l_00_odBoxOk 2
      ⟨4065, 4081, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_30 :
    hr2l_00_odBoxOk 2
      ⟨4081, 4097, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_31 :
    hr2l_00_odBoxOk 2
      ⟨4097, 4113, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_32 :
    hr2l_00_odBoxOk 2
      ⟨4113, 4129, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_33 :
    hr2l_00_odBoxOk 2
      ⟨4129, 4145, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_34 :
    hr2l_00_odBoxOk 2
      ⟨4145, 4161, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_35 :
    hr2l_00_odBoxOk 2
      ⟨4161, 4177, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_36 :
    hr2l_00_odBoxOk 2
      ⟨4177, 4193, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_37 :
    hr2l_00_odBoxOk 2
      ⟨4193, 4209, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_38 :
    hr2l_00_odBoxOk 2
      ⟨4209, 4225, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_39 :
    hr2l_00_odBoxOk 2
      ⟨4225, 4241, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_40 :
    hr2l_00_odBoxOk 2
      ⟨4241, 4257, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_41 :
    hr2l_00_odBoxOk 2
      ⟨4257, 4273, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_42 :
    hr2l_00_odBoxOk 2
      ⟨4273, 4281, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_43 :
    hr2l_00_odBoxOk 2
      ⟨4281, 4289, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_44 :
    hr2l_00_odBoxOk 2
      ⟨4289, 4297, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_45 :
    hr2l_00_odBoxOk 2
      ⟨4297, 4305, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_46 :
    hr2l_00_odBoxOk 2
      ⟨4305, 4313, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_47 :
    hr2l_00_odBoxOk 2
      ⟨4313, 4321, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_48 :
    hr2l_00_odBoxOk 2
      ⟨4321, 4329, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_49 :
    hr2l_00_odBoxOk 2
      ⟨4329, 4337, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_50 :
    hr2l_00_odBoxOk 2
      ⟨4337, 4345, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_51 :
    hr2l_00_odBoxOk 2
      ⟨4345, 4353, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_52 :
    hr2l_00_odBoxOk 2
      ⟨4353, 4361, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_53 :
    hr2l_00_odBoxOk 2
      ⟨4361, 4369, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_54 :
    hr2l_00_odBoxOk 2
      ⟨4369, 4377, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_55 :
    hr2l_00_odBoxOk 2
      ⟨4377, 4385, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_56 :
    hr2l_00_odBoxOk 2
      ⟨4385, 4393, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_57 :
    hr2l_00_odBoxOk 2
      ⟨4393, 4401, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_58 :
    hr2l_00_odBoxOk 2
      ⟨4401, 4409, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_59 :
    hr2l_00_odBoxOk 2
      ⟨4409, 4417, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_60 :
    hr2l_00_odBoxOk 2
      ⟨4417, 4425, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_61 :
    hr2l_00_odBoxOk 2
      ⟨4425, 4433, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_62 :
    hr2l_00_odBoxOk 2
      ⟨4433, 4441, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_63 :
    hr2l_00_odBoxOk 2
      ⟨4441, 4449, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_64 :
    hr2l_00_odBoxOk 2
      ⟨4449, 4457, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_65 :
    hr2l_00_odBoxOk 2
      ⟨4457, 4465, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_66 :
    hr2l_00_odBoxOk 2
      ⟨4465, 4473, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_67 :
    hr2l_00_odBoxOk 2
      ⟨4473, 4481, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_68 :
    hr2l_00_odBoxOk 2
      ⟨4481, 4489, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_69 :
    hr2l_00_odBoxOk 2
      ⟨4489, 4505, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_70 :
    hr2l_00_odBoxOk 2
      ⟨4505, 4521, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_71 :
    hr2l_00_odBoxOk 2
      ⟨4521, 4537, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_72 :
    hr2l_00_odBoxOk 2
      ⟨4537, 4553, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_73 :
    hr2l_00_odBoxOk 2
      ⟨4553, 4569, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_74 :
    hr2l_00_odBoxOk 2
      ⟨4569, 4585, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_75 :
    hr2l_00_odBoxOk 2
      ⟨4585, 4601, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_76 :
    hr2l_00_odBoxOk 2
      ⟨4601, 4617, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_77 :
    hr2l_00_odBoxOk 2
      ⟨4617, 4633, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_78 :
    hr2l_00_odBoxOk 2
      ⟨4633, 4649, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_79 :
    hr2l_00_odBoxOk 2
      ⟨4649, 4665, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_80 :
    hr2l_00_odBoxOk 2
      ⟨4665, 4681, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_81 :
    hr2l_00_odBoxOk 2
      ⟨4681, 4697, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_82 :
    hr2l_00_odBoxOk 2
      ⟨4697, 4713, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_83 :
    hr2l_00_odBoxOk 2
      ⟨4713, 4729, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_84 :
    hr2l_00_odBoxOk 2
      ⟨4729, 4745, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_85 :
    hr2l_00_odBoxOk 2
      ⟨4745, 4761, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_g0_86 :
    hr2l_00_odBoxOk 2
      ⟨4761, 4785, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def hr2l_00_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3649, 3665, 1024, 45, 13, 1, false⟩, ⟨3665, 3681, 1024, 45, 14, 1, false⟩,
   ⟨3681, 3697, 1024, 45, 14, 1, false⟩, ⟨3697, 3713, 1024, 45, 14, 1, false⟩,
   ⟨3713, 3729, 1024, 45, 14, 1, false⟩, ⟨3729, 3745, 1024, 45, 15, 1, false⟩,
   ⟨3745, 3761, 1024, 45, 15, 1, false⟩, ⟨3761, 3777, 1024, 45, 15, 1, false⟩,
   ⟨3777, 3793, 1024, 45, 15, 1, false⟩, ⟨3793, 3809, 1024, 45, 16, 1, false⟩,
   ⟨3809, 3825, 1024, 45, 16, 1, false⟩, ⟨3825, 3833, 1024, 45, 13, 1, false⟩,
   ⟨3833, 3841, 1024, 45, 13, 1, false⟩, ⟨3841, 3849, 1024, 45, 13, 1, false⟩,
   ⟨3849, 3857, 1024, 45, 13, 1, false⟩, ⟨3857, 3865, 1024, 45, 13, 1, false⟩,
   ⟨3865, 3873, 1024, 45, 13, 1, false⟩, ⟨3873, 3889, 1024, 45, 16, 1, false⟩,
   ⟨3889, 3905, 1024, 45, 16, 1, false⟩, ⟨3905, 3921, 1024, 45, 15, 1, false⟩,
   ⟨3921, 3937, 1024, 45, 15, 1, false⟩, ⟨3937, 3953, 1024, 45, 15, 1, false⟩,
   ⟨3953, 3969, 1024, 45, 15, 1, false⟩, ⟨3969, 3985, 1024, 45, 15, 1, false⟩,
   ⟨3985, 4001, 1024, 45, 15, 1, false⟩, ⟨4001, 4017, 1024, 45, 15, 1, false⟩,
   ⟨4017, 4033, 1024, 45, 15, 1, false⟩, ⟨4033, 4049, 1024, 45, 15, 1, false⟩,
   ⟨4049, 4065, 1024, 45, 15, 1, false⟩, ⟨4065, 4081, 1024, 45, 15, 1, false⟩,
   ⟨4081, 4097, 1024, 45, 15, 1, false⟩, ⟨4097, 4113, 1024, 44, 15, 1, false⟩,
   ⟨4113, 4129, 1024, 44, 15, 1, false⟩, ⟨4129, 4145, 1024, 44, 15, 1, false⟩,
   ⟨4145, 4161, 1024, 44, 15, 1, false⟩, ⟨4161, 4177, 1024, 44, 15, 1, false⟩,
   ⟨4177, 4193, 1024, 44, 15, 1, false⟩, ⟨4193, 4209, 1024, 44, 15, 1, false⟩,
   ⟨4209, 4225, 1024, 44, 15, 1, false⟩, ⟨4225, 4241, 1024, 44, 15, 1, false⟩,
   ⟨4241, 4257, 1024, 44, 15, 1, false⟩, ⟨4257, 4273, 1024, 44, 16, 1, false⟩,
   ⟨4273, 4281, 1024, 44, 13, 1, false⟩, ⟨4281, 4289, 1024, 44, 13, 1, false⟩,
   ⟨4289, 4297, 1024, 44, 13, 1, false⟩, ⟨4297, 4305, 1024, 44, 13, 1, false⟩,
   ⟨4305, 4313, 1024, 44, 13, 1, false⟩, ⟨4313, 4321, 1024, 44, 13, 1, false⟩,
   ⟨4321, 4329, 1024, 44, 13, 1, false⟩, ⟨4329, 4337, 1024, 44, 13, 1, false⟩,
   ⟨4337, 4345, 1024, 44, 13, 1, false⟩, ⟨4345, 4353, 1024, 44, 13, 1, false⟩,
   ⟨4353, 4361, 1024, 44, 13, 1, false⟩, ⟨4361, 4369, 1024, 44, 13, 1, false⟩,
   ⟨4369, 4377, 1024, 44, 14, 1, false⟩, ⟨4377, 4385, 1024, 44, 14, 1, false⟩,
   ⟨4385, 4393, 1024, 44, 14, 1, false⟩, ⟨4393, 4401, 1024, 44, 14, 1, false⟩,
   ⟨4401, 4409, 1024, 44, 13, 1, false⟩, ⟨4409, 4417, 1024, 44, 13, 1, false⟩]
private def hr2l_00_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4417, 4425, 1024, 44, 13, 1, false⟩, ⟨4425, 4433, 1024, 44, 13, 1, false⟩,
   ⟨4433, 4441, 1024, 44, 13, 1, false⟩, ⟨4441, 4449, 1024, 44, 13, 1, false⟩,
   ⟨4449, 4457, 1024, 44, 13, 1, false⟩, ⟨4457, 4465, 1024, 44, 13, 1, false⟩,
   ⟨4465, 4473, 1024, 44, 13, 1, false⟩, ⟨4473, 4481, 1024, 44, 13, 1, false⟩,
   ⟨4481, 4489, 1024, 44, 13, 1, false⟩, ⟨4489, 4505, 1024, 44, 16, 1, false⟩,
   ⟨4505, 4521, 1024, 44, 15, 1, false⟩, ⟨4521, 4537, 1024, 44, 15, 1, false⟩,
   ⟨4537, 4553, 1024, 44, 15, 1, false⟩, ⟨4553, 4569, 1024, 44, 14, 1, false⟩,
   ⟨4569, 4585, 1024, 44, 14, 1, false⟩, ⟨4585, 4601, 1024, 44, 14, 1, false⟩,
   ⟨4601, 4617, 1024, 44, 14, 1, false⟩, ⟨4617, 4633, 1024, 44, 13, 1, false⟩,
   ⟨4633, 4649, 1024, 44, 13, 1, false⟩, ⟨4649, 4665, 1024, 44, 13, 1, false⟩,
   ⟨4665, 4681, 1024, 44, 13, 1, false⟩, ⟨4681, 4697, 1024, 44, 13, 1, false⟩,
   ⟨4697, 4713, 1024, 44, 13, 1, false⟩, ⟨4713, 4729, 1024, 44, 13, 1, false⟩,
   ⟨4729, 4745, 1024, 44, 13, 1, false⟩, ⟨4745, 4761, 1024, 44, 12, 1, false⟩,
   ⟨4761, 4785, 1024, 44, 13, 1, false⟩]
private def hr2l_00_od2_g0_boxes : List OddFastBox :=
  hr2l_00_od2_g0_boxes_c0 ++ hr2l_00_od2_g0_boxes_c1
private theorem hr2l_00_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 2 48 1 4785 1024
      4417 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 2 48 1 4785 1024
      3649 1024 (hr2l_00_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_59 <|
  hr
private theorem hr2l_00_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 2 48 1 4785 1024
      4417 1024 hr2l_00_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od2_g0_86 <|
  checkOddSegFast_nil (by decide)
private theorem hr2l_00_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 2 48 1 4785 1024
      3649 1024 hr2l_00_od2_g0_boxes = true :=
  hr2l_00_od2_g0_ok_s0 <|
  hr2l_00_od2_g0_ok_last

private theorem hr2l_00_od2_g0 :
    OnRect 2057 2058 5478 5483 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 hr2l_00_alpha 48 1 2
        3649 1024 4785 1024) :=
  hr2l_00_gOddSeg 2 3649 1024 (by decide) 4785 1024 (by decide)
    hr2l_00_od2_g0_boxes rfl hr2l_00_od2_g0_ok

private theorem hr2l_00_od3_g0_0 :
    hr2l_00_odBoxOk 3
      ⟨4560, 4579, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_1 :
    hr2l_00_odBoxOk 3
      ⟨4579, 4598, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_2 :
    hr2l_00_odBoxOk 3
      ⟨4598, 4617, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_3 :
    hr2l_00_odBoxOk 3
      ⟨9234, 9253, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_4 :
    hr2l_00_odBoxOk 3
      ⟨9253, 9272, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_5 :
    hr2l_00_odBoxOk 3
      ⟨9272, 9291, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_6 :
    hr2l_00_odBoxOk 3
      ⟨9291, 9310, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_7 :
    hr2l_00_odBoxOk 3
      ⟨9310, 9329, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_8 :
    hr2l_00_odBoxOk 3
      ⟨9329, 9348, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_9 :
    hr2l_00_odBoxOk 3
      ⟨9348, 9367, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_10 :
    hr2l_00_odBoxOk 3
      ⟨9367, 9386, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_11 :
    hr2l_00_odBoxOk 3
      ⟨9386, 9405, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_12 :
    hr2l_00_odBoxOk 3
      ⟨9405, 9424, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_13 :
    hr2l_00_odBoxOk 3
      ⟨9424, 9443, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_14 :
    hr2l_00_odBoxOk 3
      ⟨9443, 9462, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_15 :
    hr2l_00_odBoxOk 3
      ⟨9462, 9481, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_16 :
    hr2l_00_odBoxOk 3
      ⟨9481, 9500, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_17 :
    hr2l_00_odBoxOk 3
      ⟨9500, 9519, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_18 :
    hr2l_00_odBoxOk 3
      ⟨9519, 9538, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_19 :
    hr2l_00_odBoxOk 3
      ⟨9538, 9557, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_20 :
    hr2l_00_odBoxOk 3
      ⟨9557, 9576, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_21 :
    hr2l_00_odBoxOk 3
      ⟨9576, 9595, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_22 :
    hr2l_00_odBoxOk 3
      ⟨9595, 9614, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_23 :
    hr2l_00_odBoxOk 3
      ⟨4807, 4826, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_24 :
    hr2l_00_odBoxOk 3
      ⟨4826, 4845, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_g0_25 :
    hr2l_00_odBoxOk 3
      ⟨4845, 4864, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def hr2l_00_od3_g0_boxes : List OddFastBox :=
  [⟨4560, 4579, 1024, 44, 14, 1, true⟩, ⟨4579, 4598, 1024, 44, 14, 1, true⟩,
   ⟨4598, 4617, 1024, 44, 14, 1, true⟩, ⟨9234, 9253, 2048, 44, 14, 1, false⟩,
   ⟨9253, 9272, 2048, 44, 14, 1, false⟩, ⟨9272, 9291, 2048, 44, 14, 1, false⟩,
   ⟨9291, 9310, 2048, 44, 14, 1, false⟩, ⟨9310, 9329, 2048, 44, 14, 1, false⟩,
   ⟨9329, 9348, 2048, 44, 14, 1, false⟩, ⟨9348, 9367, 2048, 44, 14, 1, false⟩,
   ⟨9367, 9386, 2048, 44, 14, 1, false⟩, ⟨9386, 9405, 2048, 44, 14, 1, false⟩,
   ⟨9405, 9424, 2048, 44, 14, 1, false⟩, ⟨9424, 9443, 2048, 44, 14, 1, false⟩,
   ⟨9443, 9462, 2048, 44, 14, 1, false⟩, ⟨9462, 9481, 2048, 44, 14, 1, false⟩,
   ⟨9481, 9500, 2048, 44, 14, 1, false⟩, ⟨9500, 9519, 2048, 44, 14, 1, false⟩,
   ⟨9519, 9538, 2048, 44, 13, 1, false⟩, ⟨9538, 9557, 2048, 44, 13, 1, false⟩,
   ⟨9557, 9576, 2048, 44, 13, 1, false⟩, ⟨9576, 9595, 2048, 44, 13, 1, false⟩,
   ⟨9595, 9614, 2048, 44, 13, 1, false⟩, ⟨4807, 4826, 1024, 44, 15, 1, false⟩,
   ⟨4826, 4845, 1024, 44, 14, 1, false⟩, ⟨4845, 4864, 1024, 44, 13, 1, false⟩]
private theorem hr2l_00_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 3 48 1 4864 1024 4560 1024 hr2l_00_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od3_g0_25 <|
  checkOddSegFast_nil (by decide)

private theorem hr2l_00_od3_g0 :
    OnRect 2057 2058 5478 5483 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 hr2l_00_alpha 48 1 3
        4560 1024 4864 1024) :=
  hr2l_00_gOddSeg 3 4560 1024 (by decide) 4864 1024 (by decide)
    hr2l_00_od3_g0_boxes rfl hr2l_00_od3_g0_ok

private theorem hr2l_00_od4_g0_0 :
    hr2l_00_odBoxOk 4
      ⟨6203, 6215, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od4_g0_1 :
    hr2l_00_odBoxOk 4
      ⟨6215, 6227, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od4_g0_2 :
    hr2l_00_odBoxOk 4
      ⟨6227, 6239, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od4_g0_3 :
    hr2l_00_odBoxOk 4
      ⟨6239, 6251, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od4_g0_4 :
    hr2l_00_odBoxOk 4
      ⟨6251, 6263, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od4_g0_5 :
    hr2l_00_odBoxOk 4
      ⟨6263, 6275, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od4_g0_6 :
    hr2l_00_odBoxOk 4
      ⟨6275, 6299, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private def hr2l_00_od4_g0_boxes : List OddFastBox :=
  [⟨6203, 6215, 1024, 42, 12, 1, false⟩, ⟨6215, 6227, 1024, 42, 12, 1, false⟩,
   ⟨6227, 6239, 1024, 42, 12, 1, false⟩, ⟨6239, 6251, 1024, 42, 12, 1, false⟩,
   ⟨6251, 6263, 1024, 42, 12, 1, false⟩, ⟨6263, 6275, 1024, 42, 12, 1, false⟩,
   ⟨6275, 6299, 1024, 42, 15, 1, false⟩]
private theorem hr2l_00_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 4 48 1 6299 1024 6203 1024 hr2l_00_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od4_g0_6 <|
  checkOddSegFast_nil (by decide)

private theorem hr2l_00_od4_g0 :
    OnRect 2057 2058 5478 5483 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 hr2l_00_alpha 48 1 4
        6203 1024 6299 1024) :=
  hr2l_00_gOddSeg 4 6203 1024 (by decide) 6299 1024 (by decide)
    hr2l_00_od4_g0_boxes rfl hr2l_00_od4_g0_ok

private theorem hr2l_00_od5_g0_0 :
    hr2l_00_odBoxOk 5
      ⟨3229, 3241, 512, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_g0_1 :
    hr2l_00_odBoxOk 5
      ⟨3241, 3253, 512, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_g0_2 :
    hr2l_00_odBoxOk 5
      ⟨3253, 3265, 512, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_g0_3 :
    hr2l_00_odBoxOk 5
      ⟨3265, 3277, 512, 42, 14, 1, true⟩ = true := by
  decide +kernel
private def hr2l_00_od5_g0_boxes : List OddFastBox :=
  [⟨3229, 3241, 512, 42, 14, 1, true⟩, ⟨3241, 3253, 512, 42, 15, 1, true⟩,
   ⟨3253, 3265, 512, 42, 14, 1, true⟩, ⟨3265, 3277, 512, 42, 14, 1, true⟩]
private theorem hr2l_00_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 5 48 1 3277 512 3229 512 hr2l_00_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od5_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem hr2l_00_od5_g0 :
    OnRect 2057 2058 5478 5483 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 hr2l_00_alpha 48 1 5
        3229 512 3277 512) :=
  hr2l_00_gOddSeg 5 3229 512 (by decide) 3277 512 (by decide)
    hr2l_00_od5_g0_boxes rfl hr2l_00_od5_g0_ok

private theorem hr2l_00_od5_g1_0 :
    hr2l_00_odBoxOk 5
      ⟨3515, 3527, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_g1_1 :
    hr2l_00_odBoxOk 5
      ⟨3527, 3539, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_g1_2 :
    hr2l_00_odBoxOk 5
      ⟨3539, 3551, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_g1_3 :
    hr2l_00_odBoxOk 5
      ⟨3551, 3563, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def hr2l_00_od5_g1_boxes : List OddFastBox :=
  [⟨3515, 3527, 512, 42, 12, 1, false⟩, ⟨3527, 3539, 512, 42, 12, 1, false⟩,
   ⟨3539, 3551, 512, 42, 12, 1, false⟩, ⟨3551, 3563, 512, 42, 12, 1, false⟩]
private theorem hr2l_00_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 5 48 1 3563 512 3515 512 hr2l_00_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od5_g1_3 <|
  checkOddSegFast_nil (by decide)

private theorem hr2l_00_od5_g1 :
    OnRect 2057 2058 5478 5483 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 hr2l_00_alpha 48 1 5
        3515 512 3563 512) :=
  hr2l_00_gOddSeg 5 3515 512 (by decide) 3563 512 (by decide)
    hr2l_00_od5_g1_boxes rfl hr2l_00_od5_g1_ok

private theorem hr2l_00_od6_g0_0 :
    hr2l_00_odBoxOk 6
      ⟨7887, 7903, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_g0_1 :
    hr2l_00_odBoxOk 6
      ⟨7903, 7919, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_g0_2 :
    hr2l_00_odBoxOk 6
      ⟨7919, 7935, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_g0_3 :
    hr2l_00_odBoxOk 6
      ⟨7935, 7951, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def hr2l_00_od6_g0_boxes : List OddFastBox :=
  [⟨7887, 7903, 1024, 41, 11, 1, false⟩, ⟨7903, 7919, 1024, 41, 11, 1, false⟩,
   ⟨7919, 7935, 1024, 41, 11, 1, false⟩, ⟨7935, 7951, 1024, 41, 11, 1, false⟩]
private theorem hr2l_00_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 6 48 1 7951 1024 7887 1024 hr2l_00_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem hr2l_00_od6_g0 :
    OnRect 2057 2058 5478 5483 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 hr2l_00_alpha 48 1 6
        7887 1024 7951 1024) :=
  hr2l_00_gOddSeg 6 7887 1024 (by decide) 7951 1024 (by decide)
    hr2l_00_od6_g0_boxes rfl hr2l_00_od6_g0_ok

private theorem hr2l_00_od8_g0_0 :
    hr2l_00_odBoxOk 8
      ⟨5195, 5211, 512, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od8_g0_1 :
    hr2l_00_odBoxOk 8
      ⟨5211, 5227, 512, 38, 12, 1, false⟩ = true := by
  decide +kernel
private def hr2l_00_od8_g0_boxes : List OddFastBox :=
  [⟨5195, 5211, 512, 38, 12, 1, false⟩, ⟨5211, 5227, 512, 38, 12, 1, false⟩]
private theorem hr2l_00_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 8 48 1 5227 512 5195 512 hr2l_00_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) hr2l_00_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem hr2l_00_od8_g0 :
    OnRect 2057 2058 5478 5483 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 hr2l_00_alpha 48 1 8
        5195 512 5227 512) :=
  hr2l_00_gOddSeg 8 5195 512 (by decide) 5227 512 (by decide)
    hr2l_00_od8_g0_boxes rfl hr2l_00_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
