/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR202Core

/-!
# Tile-level gap boxes for `m7hr2_02` (windows the parent `pcp051` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7hr2_02_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7hr2_02_m11 m7hr2_02_m12 m7hr2_02_m22
      m7hr2_02_m11Col m7hr2_02_m12Col m7hr2_02_m22Col
      m7hr2_02_hsI m7hr2_02_hσI m7hr2_02_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2054 2057 5488 5493 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7hr2_02_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7hr2_02_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7hr2_02_m11 m7hr2_02_m12 m7hr2_02_m22
    m7hr2_02_m11Col m7hr2_02_m12Col m7hr2_02_m22Col
    (by decide) (by decide) (by decide) m7hr2_02_mat_ok
    m7hr2_02_m11Col_ok m7hr2_02_m12Col_ok m7hr2_02_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7hr2_02_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7hr2_02_pPos m7hr2_02_pNeg
      m7hr2_02_pPosCol m7hr2_02_pNegCol
      2054 2057 5488 5493 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2054 2057 5488 5493 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2_02_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7hr2_02_δ0I.Mem s35_scale
      (((5488 + 5493 - (2054 + 2057) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7hr2_02_hδI.Mem s35_scale
      (((5493 - 5488 + (2057 - 2054) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7hr2_02_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7hr2_02_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7hr2_02_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7hr2_02_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7hr2_02_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7hr2_02_psi_ok
    m7hr2_02_pPosCol_ok m7hr2_02_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7hr2_02_ev4_g0_0 :
    m7hr2_02_evBoxOk 4
      ⟨320, 321, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private def m7hr2_02_ev4_g0_boxes : List EvenFastBox :=
  [⟨320, 321, 64, 22, 8, 1⟩]
private theorem m7hr2_02_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7hr2_02_m11 m7hr2_02_m12 m7hr2_02_m22
      m7hr2_02_m11Col m7hr2_02_m12Col m7hr2_02_m22Col
      m7hr2_02_hsI m7hr2_02_hσI m7hr2_02_heI
      4 48 1 321 64 320 64 m7hr2_02_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7hr2_02_ev4_g0_0 <|
  checkEvenSegFast_nil (by decide)

private theorem m7hr2_02_ev4_g0 :
    OnRect 2054 2057 5488 5493 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7hr2_02_alpha 48 1 4
        320 64 321 64) :=
  m7hr2_02_gEvenSeg 4 320 64 (by decide) 321 64 (by decide)
    m7hr2_02_ev4_g0_boxes rfl m7hr2_02_ev4_g0_ok

private theorem m7hr2_02_ev6_g0_0 :
    m7hr2_02_evBoxOk 6
      ⟨896, 897, 128, 21, 7, 2⟩ = true := by
  decide +kernel
private theorem m7hr2_02_ev6_g0_1 :
    m7hr2_02_evBoxOk 6
      ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private def m7hr2_02_ev6_g0_boxes : List EvenFastBox :=
  [⟨896, 897, 128, 21, 7, 2⟩, ⟨897, 898, 128, 21, 6, 1⟩]
private theorem m7hr2_02_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7hr2_02_m11 m7hr2_02_m12 m7hr2_02_m22
      m7hr2_02_m11Col m7hr2_02_m12Col m7hr2_02_m22Col
      m7hr2_02_hsI m7hr2_02_hσI m7hr2_02_heI
      6 48 1 898 128 896 128 m7hr2_02_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7hr2_02_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hr2_02_ev6_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m7hr2_02_ev6_g0 :
    OnRect 2054 2057 5488 5493 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7hr2_02_alpha 48 1 6
        896 128 898 128) :=
  m7hr2_02_gEvenSeg 6 896 128 (by decide) 898 128 (by decide)
    m7hr2_02_ev6_g0_boxes rfl m7hr2_02_ev6_g0_ok

private theorem m7hr2_02_od0_g0_0 :
    m7hr2_02_odBoxOk 0
      ⟨1813, 1823, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od0_g0_1 :
    m7hr2_02_odBoxOk 0
      ⟨1823, 1833, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m7hr2_02_od0_g0_boxes : List OddFastBox :=
  [⟨1813, 1823, 256, 41, 12, 1, false⟩, ⟨1823, 1833, 256, 41, 12, 1, false⟩]
private theorem m7hr2_02_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2_02_pPos m7hr2_02_pNeg m7hr2_02_pPosCol m7hr2_02_pNegCol
      2054 2057 5488 5493 4000 0 48 1 1833 256 1813 256 m7hr2_02_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2_02_od0_g0 :
    OnRect 2054 2057 5488 5493 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2_02_alpha 48 1 0
        1813 256 1833 256) :=
  m7hr2_02_gOddSeg 0 1813 256 (by decide) 1833 256 (by decide)
    m7hr2_02_od0_g0_boxes rfl m7hr2_02_od0_g0_ok

private theorem m7hr2_02_od2_g0_0 :
    m7hr2_02_odBoxOk 2
      ⟨3649, 3665, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_1 :
    m7hr2_02_odBoxOk 2
      ⟨3665, 3681, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_2 :
    m7hr2_02_odBoxOk 2
      ⟨3681, 3697, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_3 :
    m7hr2_02_odBoxOk 2
      ⟨3697, 3713, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_4 :
    m7hr2_02_odBoxOk 2
      ⟨3713, 3729, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_5 :
    m7hr2_02_odBoxOk 2
      ⟨3729, 3745, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_6 :
    m7hr2_02_odBoxOk 2
      ⟨3745, 3761, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_7 :
    m7hr2_02_odBoxOk 2
      ⟨3761, 3769, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_8 :
    m7hr2_02_odBoxOk 2
      ⟨3769, 3777, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_9 :
    m7hr2_02_odBoxOk 2
      ⟨3777, 3785, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_10 :
    m7hr2_02_odBoxOk 2
      ⟨3785, 3793, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_11 :
    m7hr2_02_odBoxOk 2
      ⟨3793, 3801, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_12 :
    m7hr2_02_odBoxOk 2
      ⟨3801, 3809, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_13 :
    m7hr2_02_odBoxOk 2
      ⟨3809, 3817, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_14 :
    m7hr2_02_odBoxOk 2
      ⟨3817, 3825, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_15 :
    m7hr2_02_odBoxOk 2
      ⟨3825, 3833, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_16 :
    m7hr2_02_odBoxOk 2
      ⟨3833, 3841, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_17 :
    m7hr2_02_odBoxOk 2
      ⟨3841, 3849, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_18 :
    m7hr2_02_odBoxOk 2
      ⟨3849, 3857, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_19 :
    m7hr2_02_odBoxOk 2
      ⟨3857, 3865, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_20 :
    m7hr2_02_odBoxOk 2
      ⟨3865, 3873, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_21 :
    m7hr2_02_odBoxOk 2
      ⟨3873, 3881, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_22 :
    m7hr2_02_odBoxOk 2
      ⟨3881, 3889, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_23 :
    m7hr2_02_odBoxOk 2
      ⟨3889, 3897, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_24 :
    m7hr2_02_odBoxOk 2
      ⟨3897, 3905, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_25 :
    m7hr2_02_odBoxOk 2
      ⟨3905, 3913, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_26 :
    m7hr2_02_odBoxOk 2
      ⟨3913, 3929, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_27 :
    m7hr2_02_odBoxOk 2
      ⟨3929, 3945, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_28 :
    m7hr2_02_odBoxOk 2
      ⟨3945, 3961, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_29 :
    m7hr2_02_odBoxOk 2
      ⟨3961, 3977, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_30 :
    m7hr2_02_odBoxOk 2
      ⟨3977, 3993, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_31 :
    m7hr2_02_odBoxOk 2
      ⟨3993, 4009, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_32 :
    m7hr2_02_odBoxOk 2
      ⟨4009, 4025, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_33 :
    m7hr2_02_odBoxOk 2
      ⟨4025, 4041, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_34 :
    m7hr2_02_odBoxOk 2
      ⟨4041, 4057, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_35 :
    m7hr2_02_odBoxOk 2
      ⟨4057, 4073, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_36 :
    m7hr2_02_odBoxOk 2
      ⟨4073, 4089, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_37 :
    m7hr2_02_odBoxOk 2
      ⟨4089, 4105, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_38 :
    m7hr2_02_odBoxOk 2
      ⟨4105, 4121, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_39 :
    m7hr2_02_odBoxOk 2
      ⟨4121, 4137, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_40 :
    m7hr2_02_odBoxOk 2
      ⟨4137, 4153, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_41 :
    m7hr2_02_odBoxOk 2
      ⟨4153, 4169, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_42 :
    m7hr2_02_odBoxOk 2
      ⟨4169, 4185, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_43 :
    m7hr2_02_odBoxOk 2
      ⟨4185, 4201, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_44 :
    m7hr2_02_odBoxOk 2
      ⟨4201, 4217, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_45 :
    m7hr2_02_odBoxOk 2
      ⟨4217, 4233, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_46 :
    m7hr2_02_odBoxOk 2
      ⟨4233, 4249, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_47 :
    m7hr2_02_odBoxOk 2
      ⟨4249, 4265, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_48 :
    m7hr2_02_odBoxOk 2
      ⟨4265, 4281, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_49 :
    m7hr2_02_odBoxOk 2
      ⟨4281, 4297, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_50 :
    m7hr2_02_odBoxOk 2
      ⟨4297, 4313, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_51 :
    m7hr2_02_odBoxOk 2
      ⟨4313, 4329, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_52 :
    m7hr2_02_odBoxOk 2
      ⟨4329, 4345, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_53 :
    m7hr2_02_odBoxOk 2
      ⟨4345, 4361, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_54 :
    m7hr2_02_odBoxOk 2
      ⟨4361, 4377, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_55 :
    m7hr2_02_odBoxOk 2
      ⟨4377, 4393, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_56 :
    m7hr2_02_odBoxOk 2
      ⟨4393, 4409, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_57 :
    m7hr2_02_odBoxOk 2
      ⟨4409, 4425, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_58 :
    m7hr2_02_odBoxOk 2
      ⟨4425, 4441, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_59 :
    m7hr2_02_odBoxOk 2
      ⟨4441, 4457, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_60 :
    m7hr2_02_odBoxOk 2
      ⟨4457, 4473, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_61 :
    m7hr2_02_odBoxOk 2
      ⟨4473, 4489, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_62 :
    m7hr2_02_odBoxOk 2
      ⟨4489, 4505, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_63 :
    m7hr2_02_odBoxOk 2
      ⟨4505, 4521, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_64 :
    m7hr2_02_odBoxOk 2
      ⟨4521, 4537, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_65 :
    m7hr2_02_odBoxOk 2
      ⟨4537, 4553, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_66 :
    m7hr2_02_odBoxOk 2
      ⟨4553, 4569, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_67 :
    m7hr2_02_odBoxOk 2
      ⟨4569, 4585, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_68 :
    m7hr2_02_odBoxOk 2
      ⟨4585, 4601, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_69 :
    m7hr2_02_odBoxOk 2
      ⟨4601, 4617, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_70 :
    m7hr2_02_odBoxOk 2
      ⟨4617, 4633, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_71 :
    m7hr2_02_odBoxOk 2
      ⟨4633, 4649, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_72 :
    m7hr2_02_odBoxOk 2
      ⟨4649, 4665, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_73 :
    m7hr2_02_odBoxOk 2
      ⟨4665, 4681, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_74 :
    m7hr2_02_odBoxOk 2
      ⟨4681, 4697, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_75 :
    m7hr2_02_odBoxOk 2
      ⟨4697, 4713, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_76 :
    m7hr2_02_odBoxOk 2
      ⟨4713, 4729, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_77 :
    m7hr2_02_odBoxOk 2
      ⟨4729, 4745, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_78 :
    m7hr2_02_odBoxOk 2
      ⟨4745, 4761, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od2_g0_79 :
    m7hr2_02_odBoxOk 2
      ⟨4761, 4785, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m7hr2_02_od2_g0_boxes : List OddFastBox :=
  [⟨3649, 3665, 1024, 45, 14, 1, false⟩, ⟨3665, 3681, 1024, 45, 14, 1, false⟩,
   ⟨3681, 3697, 1024, 45, 14, 1, false⟩, ⟨3697, 3713, 1024, 45, 15, 1, false⟩,
   ⟨3713, 3729, 1024, 45, 15, 1, false⟩, ⟨3729, 3745, 1024, 45, 15, 1, false⟩,
   ⟨3745, 3761, 1024, 45, 16, 1, false⟩, ⟨3761, 3769, 1024, 45, 13, 1, false⟩,
   ⟨3769, 3777, 1024, 45, 13, 1, false⟩, ⟨3777, 3785, 1024, 45, 13, 1, false⟩,
   ⟨3785, 3793, 1024, 45, 13, 1, false⟩, ⟨3793, 3801, 1024, 45, 13, 1, false⟩,
   ⟨3801, 3809, 1024, 45, 13, 1, false⟩, ⟨3809, 3817, 1024, 45, 13, 1, false⟩,
   ⟨3817, 3825, 1024, 45, 13, 1, false⟩, ⟨3825, 3833, 1024, 45, 13, 1, false⟩,
   ⟨3833, 3841, 1024, 45, 14, 1, false⟩, ⟨3841, 3849, 1024, 45, 14, 1, false⟩,
   ⟨3849, 3857, 1024, 45, 14, 1, false⟩, ⟨3857, 3865, 1024, 45, 13, 1, false⟩,
   ⟨3865, 3873, 1024, 45, 13, 1, false⟩, ⟨3873, 3881, 1024, 45, 13, 1, false⟩,
   ⟨3881, 3889, 1024, 45, 13, 1, false⟩, ⟨3889, 3897, 1024, 45, 13, 1, false⟩,
   ⟨3897, 3905, 1024, 45, 13, 1, false⟩, ⟨3905, 3913, 1024, 45, 13, 1, false⟩,
   ⟨3913, 3929, 1024, 45, 16, 1, false⟩, ⟨3929, 3945, 1024, 45, 15, 1, false⟩,
   ⟨3945, 3961, 1024, 45, 15, 1, false⟩, ⟨3961, 3977, 1024, 45, 15, 1, false⟩,
   ⟨3977, 3993, 1024, 45, 15, 1, false⟩, ⟨3993, 4009, 1024, 45, 15, 1, false⟩,
   ⟨4009, 4025, 1024, 45, 15, 1, false⟩, ⟨4025, 4041, 1024, 45, 15, 1, false⟩,
   ⟨4041, 4057, 1024, 45, 14, 1, false⟩, ⟨4057, 4073, 1024, 45, 14, 1, false⟩,
   ⟨4073, 4089, 1024, 45, 14, 1, false⟩, ⟨4089, 4105, 1024, 45, 14, 1, false⟩,
   ⟨4105, 4121, 1024, 44, 14, 1, false⟩, ⟨4121, 4137, 1024, 44, 14, 1, false⟩,
   ⟨4137, 4153, 1024, 44, 14, 1, false⟩, ⟨4153, 4169, 1024, 44, 14, 1, false⟩,
   ⟨4169, 4185, 1024, 44, 14, 1, false⟩, ⟨4185, 4201, 1024, 44, 14, 1, false⟩,
   ⟨4201, 4217, 1024, 44, 14, 1, false⟩, ⟨4217, 4233, 1024, 44, 14, 1, false⟩,
   ⟨4233, 4249, 1024, 44, 14, 1, false⟩, ⟨4249, 4265, 1024, 44, 14, 1, false⟩,
   ⟨4265, 4281, 1024, 44, 14, 1, false⟩, ⟨4281, 4297, 1024, 44, 14, 1, false⟩,
   ⟨4297, 4313, 1024, 44, 14, 1, false⟩, ⟨4313, 4329, 1024, 44, 14, 1, false⟩,
   ⟨4329, 4345, 1024, 44, 14, 1, false⟩, ⟨4345, 4361, 1024, 44, 14, 1, false⟩,
   ⟨4361, 4377, 1024, 44, 14, 1, false⟩, ⟨4377, 4393, 1024, 44, 14, 1, false⟩,
   ⟨4393, 4409, 1024, 44, 14, 1, false⟩, ⟨4409, 4425, 1024, 44, 14, 1, false⟩,
   ⟨4425, 4441, 1024, 44, 13, 1, false⟩, ⟨4441, 4457, 1024, 44, 13, 1, false⟩,
   ⟨4457, 4473, 1024, 44, 13, 1, false⟩, ⟨4473, 4489, 1024, 44, 13, 1, false⟩,
   ⟨4489, 4505, 1024, 44, 13, 1, false⟩, ⟨4505, 4521, 1024, 44, 13, 1, false⟩,
   ⟨4521, 4537, 1024, 44, 13, 1, false⟩, ⟨4537, 4553, 1024, 44, 13, 1, false⟩,
   ⟨4553, 4569, 1024, 44, 13, 1, false⟩, ⟨4569, 4585, 1024, 44, 13, 1, false⟩,
   ⟨4585, 4601, 1024, 44, 13, 1, false⟩, ⟨4601, 4617, 1024, 44, 13, 1, false⟩,
   ⟨4617, 4633, 1024, 44, 13, 1, false⟩, ⟨4633, 4649, 1024, 44, 13, 1, false⟩,
   ⟨4649, 4665, 1024, 44, 13, 1, false⟩, ⟨4665, 4681, 1024, 44, 12, 1, false⟩,
   ⟨4681, 4697, 1024, 44, 12, 1, false⟩, ⟨4697, 4713, 1024, 44, 12, 1, false⟩,
   ⟨4713, 4729, 1024, 44, 12, 1, false⟩, ⟨4729, 4745, 1024, 44, 12, 1, false⟩,
   ⟨4745, 4761, 1024, 44, 12, 1, false⟩, ⟨4761, 4785, 1024, 44, 13, 1, false⟩]
private theorem m7hr2_02_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2_02_pPos m7hr2_02_pNeg m7hr2_02_pPosCol m7hr2_02_pNegCol
      2054 2057 5488 5493 4000 2 48 1 4785 1024 3649 1024 m7hr2_02_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od2_g0_79 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2_02_od2_g0 :
    OnRect 2054 2057 5488 5493 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2_02_alpha 48 1 2
        3649 1024 4785 1024) :=
  m7hr2_02_gOddSeg 2 3649 1024 (by decide) 4785 1024 (by decide)
    m7hr2_02_od2_g0_boxes rfl m7hr2_02_od2_g0_ok

private theorem m7hr2_02_od3_g0_0 :
    m7hr2_02_odBoxOk 3
      ⟨4560, 4579, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_1 :
    m7hr2_02_odBoxOk 3
      ⟨4579, 4598, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_2 :
    m7hr2_02_odBoxOk 3
      ⟨4598, 4617, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_3 :
    m7hr2_02_odBoxOk 3
      ⟨9234, 9253, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_4 :
    m7hr2_02_odBoxOk 3
      ⟨9253, 9272, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_5 :
    m7hr2_02_odBoxOk 3
      ⟨9272, 9291, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_6 :
    m7hr2_02_odBoxOk 3
      ⟨9291, 9310, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_7 :
    m7hr2_02_odBoxOk 3
      ⟨9310, 9329, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_8 :
    m7hr2_02_odBoxOk 3
      ⟨9329, 9348, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_9 :
    m7hr2_02_odBoxOk 3
      ⟨9348, 9367, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_10 :
    m7hr2_02_odBoxOk 3
      ⟨9367, 9386, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_11 :
    m7hr2_02_odBoxOk 3
      ⟨9386, 9405, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_12 :
    m7hr2_02_odBoxOk 3
      ⟨9405, 9424, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_13 :
    m7hr2_02_odBoxOk 3
      ⟨9424, 9443, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_14 :
    m7hr2_02_odBoxOk 3
      ⟨9443, 9462, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_15 :
    m7hr2_02_odBoxOk 3
      ⟨9462, 9481, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_16 :
    m7hr2_02_odBoxOk 3
      ⟨9481, 9500, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_17 :
    m7hr2_02_odBoxOk 3
      ⟨9500, 9519, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_18 :
    m7hr2_02_odBoxOk 3
      ⟨9519, 9538, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_19 :
    m7hr2_02_odBoxOk 3
      ⟨9538, 9557, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_20 :
    m7hr2_02_odBoxOk 3
      ⟨9557, 9576, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_21 :
    m7hr2_02_odBoxOk 3
      ⟨9576, 9595, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_22 :
    m7hr2_02_odBoxOk 3
      ⟨9595, 9633, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_23 :
    m7hr2_02_odBoxOk 3
      ⟨9633, 9671, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_24 :
    m7hr2_02_odBoxOk 3
      ⟨19342, 19399, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od3_g0_25 :
    m7hr2_02_odBoxOk 3
      ⟨19399, 19456, 4096, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m7hr2_02_od3_g0_boxes : List OddFastBox :=
  [⟨4560, 4579, 1024, 44, 13, 1, true⟩, ⟨4579, 4598, 1024, 44, 14, 1, true⟩,
   ⟨4598, 4617, 1024, 44, 14, 1, true⟩, ⟨9234, 9253, 2048, 44, 13, 1, false⟩,
   ⟨9253, 9272, 2048, 44, 13, 1, false⟩, ⟨9272, 9291, 2048, 44, 13, 1, false⟩,
   ⟨9291, 9310, 2048, 44, 13, 1, false⟩, ⟨9310, 9329, 2048, 44, 13, 1, false⟩,
   ⟨9329, 9348, 2048, 44, 14, 1, false⟩, ⟨9348, 9367, 2048, 44, 14, 1, false⟩,
   ⟨9367, 9386, 2048, 44, 14, 1, false⟩, ⟨9386, 9405, 2048, 44, 14, 1, false⟩,
   ⟨9405, 9424, 2048, 44, 14, 1, false⟩, ⟨9424, 9443, 2048, 44, 14, 1, false⟩,
   ⟨9443, 9462, 2048, 44, 13, 1, false⟩, ⟨9462, 9481, 2048, 44, 13, 1, false⟩,
   ⟨9481, 9500, 2048, 44, 13, 1, false⟩, ⟨9500, 9519, 2048, 44, 13, 1, false⟩,
   ⟨9519, 9538, 2048, 44, 13, 1, false⟩, ⟨9538, 9557, 2048, 44, 13, 1, false⟩,
   ⟨9557, 9576, 2048, 44, 13, 1, false⟩, ⟨9576, 9595, 2048, 44, 13, 1, false⟩,
   ⟨9595, 9633, 2048, 44, 15, 1, false⟩, ⟨9633, 9671, 2048, 44, 14, 1, false⟩,
   ⟨19342, 19399, 4096, 44, 13, 1, false⟩, ⟨19399, 19456, 4096, 44, 12, 1, false⟩]
private theorem m7hr2_02_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2_02_pPos m7hr2_02_pNeg m7hr2_02_pPosCol m7hr2_02_pNegCol
      2054 2057 5488 5493 4000 3 48 1 19456 4096 4560 1024 m7hr2_02_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od3_g0_25 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2_02_od3_g0 :
    OnRect 2054 2057 5488 5493 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2_02_alpha 48 1 3
        4560 1024 19456 4096) :=
  m7hr2_02_gOddSeg 3 4560 1024 (by decide) 19456 4096 (by decide)
    m7hr2_02_od3_g0_boxes rfl m7hr2_02_od3_g0_ok

private theorem m7hr2_02_od4_g0_0 :
    m7hr2_02_odBoxOk 4
      ⟨6203, 6227, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od4_g0_1 :
    m7hr2_02_odBoxOk 4
      ⟨6227, 6251, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od4_g0_2 :
    m7hr2_02_odBoxOk 4
      ⟨6251, 6275, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od4_g0_3 :
    m7hr2_02_odBoxOk 4
      ⟨6275, 6299, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m7hr2_02_od4_g0_boxes : List OddFastBox :=
  [⟨6203, 6227, 1024, 42, 12, 1, false⟩, ⟨6227, 6251, 1024, 42, 12, 1, false⟩,
   ⟨6251, 6275, 1024, 42, 12, 1, false⟩, ⟨6275, 6299, 1024, 42, 12, 1, false⟩]
private theorem m7hr2_02_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2_02_pPos m7hr2_02_pNeg m7hr2_02_pPosCol m7hr2_02_pNegCol
      2054 2057 5488 5493 4000 4 48 1 6299 1024 6203 1024 m7hr2_02_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od4_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2_02_od4_g0 :
    OnRect 2054 2057 5488 5493 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2_02_alpha 48 1 4
        6203 1024 6299 1024) :=
  m7hr2_02_gOddSeg 4 6203 1024 (by decide) 6299 1024 (by decide)
    m7hr2_02_od4_g0_boxes rfl m7hr2_02_od4_g0_ok

private theorem m7hr2_02_od5_g0_0 :
    m7hr2_02_odBoxOk 5
      ⟨3229, 3241, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od5_g0_1 :
    m7hr2_02_odBoxOk 5
      ⟨3241, 3253, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od5_g0_2 :
    m7hr2_02_odBoxOk 5
      ⟨3253, 3265, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od5_g0_3 :
    m7hr2_02_odBoxOk 5
      ⟨3265, 3277, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private def m7hr2_02_od5_g0_boxes : List OddFastBox :=
  [⟨3229, 3241, 512, 42, 12, 1, true⟩, ⟨3241, 3253, 512, 42, 12, 1, true⟩,
   ⟨3253, 3265, 512, 42, 12, 1, true⟩, ⟨3265, 3277, 512, 42, 12, 1, true⟩]
private theorem m7hr2_02_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2_02_pPos m7hr2_02_pNeg m7hr2_02_pPosCol m7hr2_02_pNegCol
      2054 2057 5488 5493 4000 5 48 1 3277 512 3229 512 m7hr2_02_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od5_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2_02_od5_g0 :
    OnRect 2054 2057 5488 5493 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2_02_alpha 48 1 5
        3229 512 3277 512) :=
  m7hr2_02_gOddSeg 5 3229 512 (by decide) 3277 512 (by decide)
    m7hr2_02_od5_g0_boxes rfl m7hr2_02_od5_g0_ok

private theorem m7hr2_02_od5_g1_0 :
    m7hr2_02_odBoxOk 5
      ⟨3515, 3527, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od5_g1_1 :
    m7hr2_02_odBoxOk 5
      ⟨3527, 3539, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od5_g1_2 :
    m7hr2_02_odBoxOk 5
      ⟨3539, 3551, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od5_g1_3 :
    m7hr2_02_odBoxOk 5
      ⟨3551, 3563, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m7hr2_02_od5_g1_boxes : List OddFastBox :=
  [⟨3515, 3527, 512, 42, 12, 1, false⟩, ⟨3527, 3539, 512, 42, 12, 1, false⟩,
   ⟨3539, 3551, 512, 42, 12, 1, false⟩, ⟨3551, 3563, 512, 42, 12, 1, false⟩]
private theorem m7hr2_02_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2_02_pPos m7hr2_02_pNeg m7hr2_02_pPosCol m7hr2_02_pNegCol
      2054 2057 5488 5493 4000 5 48 1 3563 512 3515 512 m7hr2_02_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od5_g1_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2_02_od5_g1 :
    OnRect 2054 2057 5488 5493 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2_02_alpha 48 1 5
        3515 512 3563 512) :=
  m7hr2_02_gOddSeg 5 3515 512 (by decide) 3563 512 (by decide)
    m7hr2_02_od5_g1_boxes rfl m7hr2_02_od5_g1_ok

private theorem m7hr2_02_od6_g0_0 :
    m7hr2_02_odBoxOk 6
      ⟨7887, 7919, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od6_g0_1 :
    m7hr2_02_odBoxOk 6
      ⟨7919, 7951, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def m7hr2_02_od6_g0_boxes : List OddFastBox :=
  [⟨7887, 7919, 1024, 41, 13, 1, false⟩, ⟨7919, 7951, 1024, 41, 13, 1, false⟩]
private theorem m7hr2_02_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2_02_pPos m7hr2_02_pNeg m7hr2_02_pPosCol m7hr2_02_pNegCol
      2054 2057 5488 5493 4000 6 48 1 7951 1024 7887 1024 m7hr2_02_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od6_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2_02_od6_g0 :
    OnRect 2054 2057 5488 5493 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2_02_alpha 48 1 6
        7887 1024 7951 1024) :=
  m7hr2_02_gOddSeg 6 7887 1024 (by decide) 7951 1024 (by decide)
    m7hr2_02_od6_g0_boxes rfl m7hr2_02_od6_g0_ok

private theorem m7hr2_02_od8_g0_0 :
    m7hr2_02_odBoxOk 8
      ⟨5195, 5211, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_02_od8_g0_1 :
    m7hr2_02_odBoxOk 8
      ⟨5211, 5227, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private def m7hr2_02_od8_g0_boxes : List OddFastBox :=
  [⟨5195, 5211, 512, 38, 9, 1, false⟩, ⟨5211, 5227, 512, 38, 9, 1, false⟩]
private theorem m7hr2_02_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2_02_pPos m7hr2_02_pNeg m7hr2_02_pPosCol m7hr2_02_pNegCol
      2054 2057 5488 5493 4000 8 48 1 5227 512 5195 512 m7hr2_02_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_02_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2_02_od8_g0 :
    OnRect 2054 2057 5488 5493 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2_02_alpha 48 1 8
        5195 512 5227 512) :=
  m7hr2_02_gOddSeg 8 5195 512 (by decide) 5227 512 (by decide)
    m7hr2_02_od8_g0_boxes rfl m7hr2_02_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
