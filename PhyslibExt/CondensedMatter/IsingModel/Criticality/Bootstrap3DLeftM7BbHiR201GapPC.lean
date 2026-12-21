/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR201Core

/-!
# Tile-level gap boxes for `m7hr2_01` (windows the parent `pcp051` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7hr2_01_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7hr2_01_m11 m7hr2_01_m12 m7hr2_01_m22
      m7hr2_01_m11Col m7hr2_01_m12Col m7hr2_01_m22Col
      m7hr2_01_hsI m7hr2_01_hσI m7hr2_01_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2054 2057 5483 5488 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7hr2_01_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7hr2_01_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7hr2_01_m11 m7hr2_01_m12 m7hr2_01_m22
    m7hr2_01_m11Col m7hr2_01_m12Col m7hr2_01_m22Col
    (by decide) (by decide) (by decide) m7hr2_01_mat_ok
    m7hr2_01_m11Col_ok m7hr2_01_m12Col_ok m7hr2_01_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7hr2_01_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7hr2_01_pPos m7hr2_01_pNeg
      m7hr2_01_pPosCol m7hr2_01_pNegCol
      2054 2057 5483 5488 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2054 2057 5483 5488 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2_01_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7hr2_01_δ0I.Mem s35_scale
      (((5483 + 5488 - (2054 + 2057) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7hr2_01_hδI.Mem s35_scale
      (((5488 - 5483 + (2057 - 2054) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7hr2_01_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7hr2_01_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7hr2_01_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7hr2_01_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7hr2_01_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7hr2_01_psi_ok
    m7hr2_01_pPosCol_ok m7hr2_01_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7hr2_01_ev4_g0_0 :
    m7hr2_01_evBoxOk 4
      ⟨320, 321, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private def m7hr2_01_ev4_g0_boxes : List EvenFastBox :=
  [⟨320, 321, 64, 22, 8, 1⟩]
private theorem m7hr2_01_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7hr2_01_m11 m7hr2_01_m12 m7hr2_01_m22
      m7hr2_01_m11Col m7hr2_01_m12Col m7hr2_01_m22Col
      m7hr2_01_hsI m7hr2_01_hσI m7hr2_01_heI
      4 48 1 321 64 320 64 m7hr2_01_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7hr2_01_ev4_g0_0 <|
  checkEvenSegFast_nil (by decide)

private theorem m7hr2_01_ev4_g0 :
    OnRect 2054 2057 5483 5488 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7hr2_01_alpha 48 1 4
        320 64 321 64) :=
  m7hr2_01_gEvenSeg 4 320 64 (by decide) 321 64 (by decide)
    m7hr2_01_ev4_g0_boxes rfl m7hr2_01_ev4_g0_ok

private theorem m7hr2_01_ev6_g0_0 :
    m7hr2_01_evBoxOk 6
      ⟨896, 897, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr2_01_ev6_g0_1 :
    m7hr2_01_evBoxOk 6
      ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private def m7hr2_01_ev6_g0_boxes : List EvenFastBox :=
  [⟨896, 897, 128, 21, 7, 1⟩, ⟨897, 898, 128, 21, 6, 1⟩]
private theorem m7hr2_01_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7hr2_01_m11 m7hr2_01_m12 m7hr2_01_m22
      m7hr2_01_m11Col m7hr2_01_m12Col m7hr2_01_m22Col
      m7hr2_01_hsI m7hr2_01_hσI m7hr2_01_heI
      6 48 1 898 128 896 128 m7hr2_01_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7hr2_01_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hr2_01_ev6_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m7hr2_01_ev6_g0 :
    OnRect 2054 2057 5483 5488 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7hr2_01_alpha 48 1 6
        896 128 898 128) :=
  m7hr2_01_gEvenSeg 6 896 128 (by decide) 898 128 (by decide)
    m7hr2_01_ev6_g0_boxes rfl m7hr2_01_ev6_g0_ok

private theorem m7hr2_01_od0_g0_0 :
    m7hr2_01_odBoxOk 0
      ⟨1813, 1818, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od0_g0_1 :
    m7hr2_01_odBoxOk 0
      ⟨1818, 1823, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od0_g0_2 :
    m7hr2_01_odBoxOk 0
      ⟨1823, 1828, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od0_g0_3 :
    m7hr2_01_odBoxOk 0
      ⟨1828, 1833, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m7hr2_01_od0_g0_boxes : List OddFastBox :=
  [⟨1813, 1818, 256, 41, 11, 1, false⟩, ⟨1818, 1823, 256, 41, 11, 1, false⟩,
   ⟨1823, 1828, 256, 41, 11, 1, false⟩, ⟨1828, 1833, 256, 41, 11, 1, false⟩]
private theorem m7hr2_01_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2_01_pPos m7hr2_01_pNeg m7hr2_01_pPosCol m7hr2_01_pNegCol
      2054 2057 5483 5488 4000 0 48 1 1833 256 1813 256 m7hr2_01_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od0_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2_01_od0_g0 :
    OnRect 2054 2057 5483 5488 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2_01_alpha 48 1 0
        1813 256 1833 256) :=
  m7hr2_01_gOddSeg 0 1813 256 (by decide) 1833 256 (by decide)
    m7hr2_01_od0_g0_boxes rfl m7hr2_01_od0_g0_ok

private theorem m7hr2_01_od2_g0_0 :
    m7hr2_01_odBoxOk 2
      ⟨3649, 3665, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_1 :
    m7hr2_01_odBoxOk 2
      ⟨3665, 3681, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_2 :
    m7hr2_01_odBoxOk 2
      ⟨3681, 3697, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_3 :
    m7hr2_01_odBoxOk 2
      ⟨3697, 3713, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_4 :
    m7hr2_01_odBoxOk 2
      ⟨3713, 3729, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_5 :
    m7hr2_01_odBoxOk 2
      ⟨3729, 3745, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_6 :
    m7hr2_01_odBoxOk 2
      ⟨3745, 3761, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_7 :
    m7hr2_01_odBoxOk 2
      ⟨3761, 3777, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_8 :
    m7hr2_01_odBoxOk 2
      ⟨3777, 3793, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_9 :
    m7hr2_01_odBoxOk 2
      ⟨3793, 3809, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_10 :
    m7hr2_01_odBoxOk 2
      ⟨3809, 3825, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_11 :
    m7hr2_01_odBoxOk 2
      ⟨3825, 3841, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_12 :
    m7hr2_01_odBoxOk 2
      ⟨3841, 3857, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_13 :
    m7hr2_01_odBoxOk 2
      ⟨3857, 3873, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_14 :
    m7hr2_01_odBoxOk 2
      ⟨3873, 3889, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_15 :
    m7hr2_01_odBoxOk 2
      ⟨3889, 3905, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_16 :
    m7hr2_01_odBoxOk 2
      ⟨3905, 3921, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_17 :
    m7hr2_01_odBoxOk 2
      ⟨3921, 3937, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_18 :
    m7hr2_01_odBoxOk 2
      ⟨3937, 3953, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_19 :
    m7hr2_01_odBoxOk 2
      ⟨3953, 3969, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_20 :
    m7hr2_01_odBoxOk 2
      ⟨3969, 3985, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_21 :
    m7hr2_01_odBoxOk 2
      ⟨3985, 4001, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_22 :
    m7hr2_01_odBoxOk 2
      ⟨4001, 4017, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_23 :
    m7hr2_01_odBoxOk 2
      ⟨4017, 4033, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_24 :
    m7hr2_01_odBoxOk 2
      ⟨4033, 4049, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_25 :
    m7hr2_01_odBoxOk 2
      ⟨4049, 4065, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_26 :
    m7hr2_01_odBoxOk 2
      ⟨4065, 4081, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_27 :
    m7hr2_01_odBoxOk 2
      ⟨4081, 4097, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_28 :
    m7hr2_01_odBoxOk 2
      ⟨4097, 4113, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_29 :
    m7hr2_01_odBoxOk 2
      ⟨4113, 4129, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_30 :
    m7hr2_01_odBoxOk 2
      ⟨4129, 4145, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_31 :
    m7hr2_01_odBoxOk 2
      ⟨4145, 4161, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_32 :
    m7hr2_01_odBoxOk 2
      ⟨4161, 4177, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_33 :
    m7hr2_01_odBoxOk 2
      ⟨4177, 4193, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_34 :
    m7hr2_01_odBoxOk 2
      ⟨4193, 4209, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_35 :
    m7hr2_01_odBoxOk 2
      ⟨4209, 4225, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_36 :
    m7hr2_01_odBoxOk 2
      ⟨4225, 4241, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_37 :
    m7hr2_01_odBoxOk 2
      ⟨4241, 4257, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_38 :
    m7hr2_01_odBoxOk 2
      ⟨4257, 4273, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_39 :
    m7hr2_01_odBoxOk 2
      ⟨4273, 4289, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_40 :
    m7hr2_01_odBoxOk 2
      ⟨4289, 4305, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_41 :
    m7hr2_01_odBoxOk 2
      ⟨4305, 4321, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_42 :
    m7hr2_01_odBoxOk 2
      ⟨4321, 4337, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_43 :
    m7hr2_01_odBoxOk 2
      ⟨4337, 4353, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_44 :
    m7hr2_01_odBoxOk 2
      ⟨4353, 4369, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_45 :
    m7hr2_01_odBoxOk 2
      ⟨4369, 4385, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_46 :
    m7hr2_01_odBoxOk 2
      ⟨4385, 4401, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_47 :
    m7hr2_01_odBoxOk 2
      ⟨4401, 4417, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_48 :
    m7hr2_01_odBoxOk 2
      ⟨4417, 4433, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_49 :
    m7hr2_01_odBoxOk 2
      ⟨4433, 4449, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_50 :
    m7hr2_01_odBoxOk 2
      ⟨4449, 4465, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_51 :
    m7hr2_01_odBoxOk 2
      ⟨4465, 4481, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_52 :
    m7hr2_01_odBoxOk 2
      ⟨4481, 4497, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_53 :
    m7hr2_01_odBoxOk 2
      ⟨4497, 4513, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_54 :
    m7hr2_01_odBoxOk 2
      ⟨4513, 4529, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_55 :
    m7hr2_01_odBoxOk 2
      ⟨4529, 4545, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_56 :
    m7hr2_01_odBoxOk 2
      ⟨4545, 4561, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_57 :
    m7hr2_01_odBoxOk 2
      ⟨4561, 4577, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_58 :
    m7hr2_01_odBoxOk 2
      ⟨4577, 4593, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_59 :
    m7hr2_01_odBoxOk 2
      ⟨4593, 4609, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_60 :
    m7hr2_01_odBoxOk 2
      ⟨4609, 4625, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_61 :
    m7hr2_01_odBoxOk 2
      ⟨4625, 4641, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_62 :
    m7hr2_01_odBoxOk 2
      ⟨4641, 4657, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_63 :
    m7hr2_01_odBoxOk 2
      ⟨4657, 4673, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_64 :
    m7hr2_01_odBoxOk 2
      ⟨4673, 4689, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_65 :
    m7hr2_01_odBoxOk 2
      ⟨4689, 4705, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_66 :
    m7hr2_01_odBoxOk 2
      ⟨4705, 4721, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_67 :
    m7hr2_01_odBoxOk 2
      ⟨4721, 4737, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_68 :
    m7hr2_01_odBoxOk 2
      ⟨4737, 4753, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_69 :
    m7hr2_01_odBoxOk 2
      ⟨4753, 4769, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od2_g0_70 :
    m7hr2_01_odBoxOk 2
      ⟨4769, 4785, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m7hr2_01_od2_g0_boxes : List OddFastBox :=
  [⟨3649, 3665, 1024, 45, 13, 1, false⟩, ⟨3665, 3681, 1024, 45, 14, 1, false⟩,
   ⟨3681, 3697, 1024, 45, 14, 1, false⟩, ⟨3697, 3713, 1024, 45, 14, 1, false⟩,
   ⟨3713, 3729, 1024, 45, 14, 1, false⟩, ⟨3729, 3745, 1024, 45, 15, 1, false⟩,
   ⟨3745, 3761, 1024, 45, 15, 1, false⟩, ⟨3761, 3777, 1024, 45, 15, 1, false⟩,
   ⟨3777, 3793, 1024, 45, 15, 1, false⟩, ⟨3793, 3809, 1024, 45, 16, 1, false⟩,
   ⟨3809, 3825, 1024, 45, 16, 1, false⟩, ⟨3825, 3841, 1024, 45, 16, 1, false⟩,
   ⟨3841, 3857, 1024, 45, 16, 1, false⟩, ⟨3857, 3873, 1024, 45, 16, 1, false⟩,
   ⟨3873, 3889, 1024, 45, 15, 1, false⟩, ⟨3889, 3905, 1024, 45, 15, 1, false⟩,
   ⟨3905, 3921, 1024, 45, 15, 1, false⟩, ⟨3921, 3937, 1024, 45, 15, 1, false⟩,
   ⟨3937, 3953, 1024, 45, 15, 1, false⟩, ⟨3953, 3969, 1024, 45, 15, 1, false⟩,
   ⟨3969, 3985, 1024, 45, 15, 1, false⟩, ⟨3985, 4001, 1024, 45, 15, 1, false⟩,
   ⟨4001, 4017, 1024, 45, 15, 1, false⟩, ⟨4017, 4033, 1024, 45, 14, 1, false⟩,
   ⟨4033, 4049, 1024, 45, 14, 1, false⟩, ⟨4049, 4065, 1024, 45, 14, 1, false⟩,
   ⟨4065, 4081, 1024, 45, 14, 1, false⟩, ⟨4081, 4097, 1024, 45, 14, 1, false⟩,
   ⟨4097, 4113, 1024, 44, 14, 1, false⟩, ⟨4113, 4129, 1024, 44, 14, 1, false⟩,
   ⟨4129, 4145, 1024, 44, 14, 1, false⟩, ⟨4145, 4161, 1024, 44, 14, 1, false⟩,
   ⟨4161, 4177, 1024, 44, 14, 1, false⟩, ⟨4177, 4193, 1024, 44, 14, 1, false⟩,
   ⟨4193, 4209, 1024, 44, 14, 1, false⟩, ⟨4209, 4225, 1024, 44, 14, 1, false⟩,
   ⟨4225, 4241, 1024, 44, 14, 1, false⟩, ⟨4241, 4257, 1024, 44, 14, 1, false⟩,
   ⟨4257, 4273, 1024, 44, 14, 1, false⟩, ⟨4273, 4289, 1024, 44, 14, 1, false⟩,
   ⟨4289, 4305, 1024, 44, 14, 1, false⟩, ⟨4305, 4321, 1024, 44, 14, 1, false⟩,
   ⟨4321, 4337, 1024, 44, 14, 1, false⟩, ⟨4337, 4353, 1024, 44, 14, 1, false⟩,
   ⟨4353, 4369, 1024, 44, 14, 1, false⟩, ⟨4369, 4385, 1024, 44, 14, 1, false⟩,
   ⟨4385, 4401, 1024, 44, 14, 1, false⟩, ⟨4401, 4417, 1024, 44, 14, 1, false⟩,
   ⟨4417, 4433, 1024, 44, 14, 1, false⟩, ⟨4433, 4449, 1024, 44, 14, 1, false⟩,
   ⟨4449, 4465, 1024, 44, 14, 1, false⟩, ⟨4465, 4481, 1024, 44, 14, 1, false⟩,
   ⟨4481, 4497, 1024, 44, 14, 1, false⟩, ⟨4497, 4513, 1024, 44, 14, 1, false⟩,
   ⟨4513, 4529, 1024, 44, 13, 1, false⟩, ⟨4529, 4545, 1024, 44, 13, 1, false⟩,
   ⟨4545, 4561, 1024, 44, 13, 1, false⟩, ⟨4561, 4577, 1024, 44, 13, 1, false⟩,
   ⟨4577, 4593, 1024, 44, 13, 1, false⟩, ⟨4593, 4609, 1024, 44, 13, 1, false⟩,
   ⟨4609, 4625, 1024, 44, 13, 1, false⟩, ⟨4625, 4641, 1024, 44, 13, 1, false⟩,
   ⟨4641, 4657, 1024, 44, 13, 1, false⟩, ⟨4657, 4673, 1024, 44, 13, 1, false⟩,
   ⟨4673, 4689, 1024, 44, 13, 1, false⟩, ⟨4689, 4705, 1024, 44, 13, 1, false⟩,
   ⟨4705, 4721, 1024, 44, 12, 1, false⟩, ⟨4721, 4737, 1024, 44, 12, 1, false⟩,
   ⟨4737, 4753, 1024, 44, 12, 1, false⟩, ⟨4753, 4769, 1024, 44, 12, 1, false⟩,
   ⟨4769, 4785, 1024, 44, 12, 1, false⟩]
private theorem m7hr2_01_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2_01_pPos m7hr2_01_pNeg m7hr2_01_pPosCol m7hr2_01_pNegCol
      2054 2057 5483 5488 4000 2 48 1 4785 1024 3649 1024 m7hr2_01_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od2_g0_70 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2_01_od2_g0 :
    OnRect 2054 2057 5483 5488 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2_01_alpha 48 1 2
        3649 1024 4785 1024) :=
  m7hr2_01_gOddSeg 2 3649 1024 (by decide) 4785 1024 (by decide)
    m7hr2_01_od2_g0_boxes rfl m7hr2_01_od2_g0_ok

private theorem m7hr2_01_od3_g0_0 :
    m7hr2_01_odBoxOk 3
      ⟨4560, 4579, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_1 :
    m7hr2_01_odBoxOk 3
      ⟨4579, 4598, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_2 :
    m7hr2_01_odBoxOk 3
      ⟨4598, 4617, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_3 :
    m7hr2_01_odBoxOk 3
      ⟨9234, 9253, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_4 :
    m7hr2_01_odBoxOk 3
      ⟨9253, 9272, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_5 :
    m7hr2_01_odBoxOk 3
      ⟨9272, 9291, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_6 :
    m7hr2_01_odBoxOk 3
      ⟨9291, 9310, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_7 :
    m7hr2_01_odBoxOk 3
      ⟨9310, 9329, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_8 :
    m7hr2_01_odBoxOk 3
      ⟨9329, 9348, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_9 :
    m7hr2_01_odBoxOk 3
      ⟨9348, 9367, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_10 :
    m7hr2_01_odBoxOk 3
      ⟨9367, 9386, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_11 :
    m7hr2_01_odBoxOk 3
      ⟨9386, 9405, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_12 :
    m7hr2_01_odBoxOk 3
      ⟨9405, 9424, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_13 :
    m7hr2_01_odBoxOk 3
      ⟨9424, 9443, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_14 :
    m7hr2_01_odBoxOk 3
      ⟨9443, 9462, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_15 :
    m7hr2_01_odBoxOk 3
      ⟨9462, 9481, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_16 :
    m7hr2_01_odBoxOk 3
      ⟨9481, 9500, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_17 :
    m7hr2_01_odBoxOk 3
      ⟨9500, 9519, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_18 :
    m7hr2_01_odBoxOk 3
      ⟨9519, 9538, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_19 :
    m7hr2_01_odBoxOk 3
      ⟨9538, 9557, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_20 :
    m7hr2_01_odBoxOk 3
      ⟨9557, 9576, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_21 :
    m7hr2_01_odBoxOk 3
      ⟨9576, 9595, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_22 :
    m7hr2_01_odBoxOk 3
      ⟨9595, 9633, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_23 :
    m7hr2_01_odBoxOk 3
      ⟨9633, 9671, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_24 :
    m7hr2_01_odBoxOk 3
      ⟨19342, 19399, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_g0_25 :
    m7hr2_01_odBoxOk 3
      ⟨19399, 19456, 4096, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m7hr2_01_od3_g0_boxes : List OddFastBox :=
  [⟨4560, 4579, 1024, 44, 13, 1, true⟩, ⟨4579, 4598, 1024, 44, 14, 1, true⟩,
   ⟨4598, 4617, 1024, 44, 14, 1, true⟩, ⟨9234, 9253, 2048, 44, 13, 1, false⟩,
   ⟨9253, 9272, 2048, 44, 14, 1, false⟩, ⟨9272, 9291, 2048, 44, 14, 1, false⟩,
   ⟨9291, 9310, 2048, 44, 14, 1, false⟩, ⟨9310, 9329, 2048, 44, 14, 1, false⟩,
   ⟨9329, 9348, 2048, 44, 14, 1, false⟩, ⟨9348, 9367, 2048, 44, 14, 1, false⟩,
   ⟨9367, 9386, 2048, 44, 14, 1, false⟩, ⟨9386, 9405, 2048, 44, 14, 1, false⟩,
   ⟨9405, 9424, 2048, 44, 14, 1, false⟩, ⟨9424, 9443, 2048, 44, 14, 1, false⟩,
   ⟨9443, 9462, 2048, 44, 14, 1, false⟩, ⟨9462, 9481, 2048, 44, 13, 1, false⟩,
   ⟨9481, 9500, 2048, 44, 13, 1, false⟩, ⟨9500, 9519, 2048, 44, 13, 1, false⟩,
   ⟨9519, 9538, 2048, 44, 13, 1, false⟩, ⟨9538, 9557, 2048, 44, 13, 1, false⟩,
   ⟨9557, 9576, 2048, 44, 13, 1, false⟩, ⟨9576, 9595, 2048, 44, 13, 1, false⟩,
   ⟨9595, 9633, 2048, 44, 15, 1, false⟩, ⟨9633, 9671, 2048, 44, 14, 1, false⟩,
   ⟨19342, 19399, 4096, 44, 13, 1, false⟩, ⟨19399, 19456, 4096, 44, 12, 1, false⟩]
private theorem m7hr2_01_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2_01_pPos m7hr2_01_pNeg m7hr2_01_pPosCol m7hr2_01_pNegCol
      2054 2057 5483 5488 4000 3 48 1 19456 4096 4560 1024 m7hr2_01_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od3_g0_25 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2_01_od3_g0 :
    OnRect 2054 2057 5483 5488 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2_01_alpha 48 1 3
        4560 1024 19456 4096) :=
  m7hr2_01_gOddSeg 3 4560 1024 (by decide) 19456 4096 (by decide)
    m7hr2_01_od3_g0_boxes rfl m7hr2_01_od3_g0_ok

private theorem m7hr2_01_od4_g0_0 :
    m7hr2_01_odBoxOk 4
      ⟨6203, 6227, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od4_g0_1 :
    m7hr2_01_odBoxOk 4
      ⟨6227, 6251, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od4_g0_2 :
    m7hr2_01_odBoxOk 4
      ⟨6251, 6275, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od4_g0_3 :
    m7hr2_01_odBoxOk 4
      ⟨6275, 6299, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m7hr2_01_od4_g0_boxes : List OddFastBox :=
  [⟨6203, 6227, 1024, 42, 13, 1, false⟩, ⟨6227, 6251, 1024, 42, 13, 1, false⟩,
   ⟨6251, 6275, 1024, 42, 13, 1, false⟩, ⟨6275, 6299, 1024, 42, 12, 1, false⟩]
private theorem m7hr2_01_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2_01_pPos m7hr2_01_pNeg m7hr2_01_pPosCol m7hr2_01_pNegCol
      2054 2057 5483 5488 4000 4 48 1 6299 1024 6203 1024 m7hr2_01_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od4_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2_01_od4_g0 :
    OnRect 2054 2057 5483 5488 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2_01_alpha 48 1 4
        6203 1024 6299 1024) :=
  m7hr2_01_gOddSeg 4 6203 1024 (by decide) 6299 1024 (by decide)
    m7hr2_01_od4_g0_boxes rfl m7hr2_01_od4_g0_ok

private theorem m7hr2_01_od5_g0_0 :
    m7hr2_01_odBoxOk 5
      ⟨3229, 3241, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od5_g0_1 :
    m7hr2_01_odBoxOk 5
      ⟨3241, 3253, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od5_g0_2 :
    m7hr2_01_odBoxOk 5
      ⟨3253, 3265, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od5_g0_3 :
    m7hr2_01_odBoxOk 5
      ⟨3265, 3277, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private def m7hr2_01_od5_g0_boxes : List OddFastBox :=
  [⟨3229, 3241, 512, 42, 12, 1, true⟩, ⟨3241, 3253, 512, 42, 12, 1, true⟩,
   ⟨3253, 3265, 512, 42, 12, 1, true⟩, ⟨3265, 3277, 512, 42, 12, 1, true⟩]
private theorem m7hr2_01_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2_01_pPos m7hr2_01_pNeg m7hr2_01_pPosCol m7hr2_01_pNegCol
      2054 2057 5483 5488 4000 5 48 1 3277 512 3229 512 m7hr2_01_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od5_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2_01_od5_g0 :
    OnRect 2054 2057 5483 5488 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2_01_alpha 48 1 5
        3229 512 3277 512) :=
  m7hr2_01_gOddSeg 5 3229 512 (by decide) 3277 512 (by decide)
    m7hr2_01_od5_g0_boxes rfl m7hr2_01_od5_g0_ok

private theorem m7hr2_01_od5_g1_0 :
    m7hr2_01_odBoxOk 5
      ⟨3515, 3527, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od5_g1_1 :
    m7hr2_01_odBoxOk 5
      ⟨3527, 3539, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od5_g1_2 :
    m7hr2_01_odBoxOk 5
      ⟨3539, 3551, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od5_g1_3 :
    m7hr2_01_odBoxOk 5
      ⟨3551, 3563, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m7hr2_01_od5_g1_boxes : List OddFastBox :=
  [⟨3515, 3527, 512, 42, 12, 1, false⟩, ⟨3527, 3539, 512, 42, 12, 1, false⟩,
   ⟨3539, 3551, 512, 42, 12, 1, false⟩, ⟨3551, 3563, 512, 42, 12, 1, false⟩]
private theorem m7hr2_01_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2_01_pPos m7hr2_01_pNeg m7hr2_01_pPosCol m7hr2_01_pNegCol
      2054 2057 5483 5488 4000 5 48 1 3563 512 3515 512 m7hr2_01_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od5_g1_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2_01_od5_g1 :
    OnRect 2054 2057 5483 5488 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2_01_alpha 48 1 5
        3515 512 3563 512) :=
  m7hr2_01_gOddSeg 5 3515 512 (by decide) 3563 512 (by decide)
    m7hr2_01_od5_g1_boxes rfl m7hr2_01_od5_g1_ok

private theorem m7hr2_01_od6_g0_0 :
    m7hr2_01_odBoxOk 6
      ⟨7887, 7903, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od6_g0_1 :
    m7hr2_01_odBoxOk 6
      ⟨7903, 7919, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od6_g0_2 :
    m7hr2_01_odBoxOk 6
      ⟨7919, 7951, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private def m7hr2_01_od6_g0_boxes : List OddFastBox :=
  [⟨7887, 7903, 1024, 41, 11, 1, false⟩, ⟨7903, 7919, 1024, 41, 11, 1, false⟩,
   ⟨7919, 7951, 1024, 41, 14, 1, false⟩]
private theorem m7hr2_01_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2_01_pPos m7hr2_01_pNeg m7hr2_01_pPosCol m7hr2_01_pNegCol
      2054 2057 5483 5488 4000 6 48 1 7951 1024 7887 1024 m7hr2_01_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od6_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2_01_od6_g0 :
    OnRect 2054 2057 5483 5488 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2_01_alpha 48 1 6
        7887 1024 7951 1024) :=
  m7hr2_01_gOddSeg 6 7887 1024 (by decide) 7951 1024 (by decide)
    m7hr2_01_od6_g0_boxes rfl m7hr2_01_od6_g0_ok

private theorem m7hr2_01_od8_g0_0 :
    m7hr2_01_odBoxOk 8
      ⟨5195, 5211, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od8_g0_1 :
    m7hr2_01_odBoxOk 8
      ⟨5211, 5227, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private def m7hr2_01_od8_g0_boxes : List OddFastBox :=
  [⟨5195, 5211, 512, 38, 10, 1, false⟩, ⟨5211, 5227, 512, 38, 10, 1, false⟩]
private theorem m7hr2_01_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr2_01_pPos m7hr2_01_pNeg m7hr2_01_pPosCol m7hr2_01_pNegCol
      2054 2057 5483 5488 4000 8 48 1 5227 512 5195 512 m7hr2_01_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr2_01_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr2_01_od8_g0 :
    OnRect 2054 2057 5483 5488 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr2_01_alpha 48 1 8
        5195 512 5227 512) :=
  m7hr2_01_gOddSeg 8 5195 512 (by decide) 5227 512 (by decide)
    m7hr2_01_od8_g0_boxes rfl m7hr2_01_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
