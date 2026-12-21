/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR101Core

/-!
# Tile-level gap boxes for `m7hr1_01` (windows the parent `pcp092` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7hr1_01_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7hr1_01_m11 m7hr1_01_m12 m7hr1_01_m22
      m7hr1_01_m11Col m7hr1_01_m12Col m7hr1_01_m22Col
      m7hr1_01_hsI m7hr1_01_hσI m7hr1_01_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2054 2057 5466 5472 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7hr1_01_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7hr1_01_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7hr1_01_m11 m7hr1_01_m12 m7hr1_01_m22
    m7hr1_01_m11Col m7hr1_01_m12Col m7hr1_01_m22Col
    (by decide) (by decide) (by decide) m7hr1_01_mat_ok
    m7hr1_01_m11Col_ok m7hr1_01_m12Col_ok m7hr1_01_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7hr1_01_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7hr1_01_pPos m7hr1_01_pNeg
      m7hr1_01_pPosCol m7hr1_01_pNegCol
      2054 2057 5466 5472 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2054 2057 5466 5472 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr1_01_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7hr1_01_δ0I.Mem s35_scale
      (((5466 + 5472 - (2054 + 2057) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7hr1_01_hδI.Mem s35_scale
      (((5472 - 5466 + (2057 - 2054) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7hr1_01_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7hr1_01_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7hr1_01_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7hr1_01_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7hr1_01_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7hr1_01_psi_ok
    m7hr1_01_pPosCol_ok m7hr1_01_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7hr1_01_ev6_g0_0 :
    m7hr1_01_evBoxOk 6
      ⟨1792, 1793, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_01_ev6_g0_1 :
    m7hr1_01_evBoxOk 6
      ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_01_ev6_g0_2 :
    m7hr1_01_evBoxOk 6
      ⟨1795, 1796, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private def m7hr1_01_ev6_g0_boxes : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 6, 1⟩, ⟨1793, 1795, 256, 21, 6, 1⟩, ⟨1795, 1796, 256, 25, 5, 1⟩]
private theorem m7hr1_01_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7hr1_01_m11 m7hr1_01_m12 m7hr1_01_m22
      m7hr1_01_m11Col m7hr1_01_m12Col m7hr1_01_m22Col
      m7hr1_01_hsI m7hr1_01_hσI m7hr1_01_heI
      6 48 1 1796 256 1792 256 m7hr1_01_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7hr1_01_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hr1_01_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hr1_01_ev6_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m7hr1_01_ev6_g0 :
    OnRect 2054 2057 5466 5472 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7hr1_01_alpha 48 1 6
        1792 256 1796 256) :=
  m7hr1_01_gEvenSeg 6 1792 256 (by decide) 1796 256 (by decide)
    m7hr1_01_ev6_g0_boxes rfl m7hr1_01_ev6_g0_ok

private theorem m7hr1_01_od2_g0_0 :
    m7hr1_01_odBoxOk 2
      ⟨3679, 3694, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_1 :
    m7hr1_01_odBoxOk 2
      ⟨3694, 3709, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_2 :
    m7hr1_01_odBoxOk 2
      ⟨3709, 3724, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_3 :
    m7hr1_01_odBoxOk 2
      ⟨3724, 3739, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_4 :
    m7hr1_01_odBoxOk 2
      ⟨3739, 3754, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_5 :
    m7hr1_01_odBoxOk 2
      ⟨3754, 3769, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_6 :
    m7hr1_01_odBoxOk 2
      ⟨3769, 3784, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_7 :
    m7hr1_01_odBoxOk 2
      ⟨3784, 3799, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_8 :
    m7hr1_01_odBoxOk 2
      ⟨3799, 3814, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_9 :
    m7hr1_01_odBoxOk 2
      ⟨3814, 3829, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_10 :
    m7hr1_01_odBoxOk 2
      ⟨3829, 3844, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_11 :
    m7hr1_01_odBoxOk 2
      ⟨3844, 3859, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_12 :
    m7hr1_01_odBoxOk 2
      ⟨3859, 3874, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_13 :
    m7hr1_01_odBoxOk 2
      ⟨3874, 3889, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_14 :
    m7hr1_01_odBoxOk 2
      ⟨3889, 3904, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_15 :
    m7hr1_01_odBoxOk 2
      ⟨3904, 3919, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_16 :
    m7hr1_01_odBoxOk 2
      ⟨3919, 3934, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_17 :
    m7hr1_01_odBoxOk 2
      ⟨3934, 3949, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_18 :
    m7hr1_01_odBoxOk 2
      ⟨3949, 3964, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_19 :
    m7hr1_01_odBoxOk 2
      ⟨3964, 3979, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_20 :
    m7hr1_01_odBoxOk 2
      ⟨3979, 3994, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_21 :
    m7hr1_01_odBoxOk 2
      ⟨3994, 4009, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_22 :
    m7hr1_01_odBoxOk 2
      ⟨4009, 4024, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_23 :
    m7hr1_01_odBoxOk 2
      ⟨4024, 4039, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_24 :
    m7hr1_01_odBoxOk 2
      ⟨4039, 4054, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_25 :
    m7hr1_01_odBoxOk 2
      ⟨4054, 4069, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_26 :
    m7hr1_01_odBoxOk 2
      ⟨4069, 4084, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_27 :
    m7hr1_01_odBoxOk 2
      ⟨4084, 4099, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_28 :
    m7hr1_01_odBoxOk 2
      ⟨4099, 4114, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_29 :
    m7hr1_01_odBoxOk 2
      ⟨4114, 4129, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_30 :
    m7hr1_01_odBoxOk 2
      ⟨4129, 4144, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_31 :
    m7hr1_01_odBoxOk 2
      ⟨4144, 4159, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_32 :
    m7hr1_01_odBoxOk 2
      ⟨4159, 4174, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_33 :
    m7hr1_01_odBoxOk 2
      ⟨4174, 4189, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_34 :
    m7hr1_01_odBoxOk 2
      ⟨4189, 4204, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_35 :
    m7hr1_01_odBoxOk 2
      ⟨4204, 4219, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_36 :
    m7hr1_01_odBoxOk 2
      ⟨4219, 4234, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_37 :
    m7hr1_01_odBoxOk 2
      ⟨4234, 4249, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_38 :
    m7hr1_01_odBoxOk 2
      ⟨4249, 4264, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_39 :
    m7hr1_01_odBoxOk 2
      ⟨4264, 4279, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_40 :
    m7hr1_01_odBoxOk 2
      ⟨4279, 4294, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_41 :
    m7hr1_01_odBoxOk 2
      ⟨4294, 4309, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_42 :
    m7hr1_01_odBoxOk 2
      ⟨4309, 4324, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_43 :
    m7hr1_01_odBoxOk 2
      ⟨4324, 4339, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_44 :
    m7hr1_01_odBoxOk 2
      ⟨4339, 4354, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_45 :
    m7hr1_01_odBoxOk 2
      ⟨4354, 4369, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_46 :
    m7hr1_01_odBoxOk 2
      ⟨4369, 4384, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_47 :
    m7hr1_01_odBoxOk 2
      ⟨4384, 4399, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_48 :
    m7hr1_01_odBoxOk 2
      ⟨4399, 4414, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_49 :
    m7hr1_01_odBoxOk 2
      ⟨4414, 4429, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_50 :
    m7hr1_01_odBoxOk 2
      ⟨4429, 4444, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_51 :
    m7hr1_01_odBoxOk 2
      ⟨4444, 4459, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_52 :
    m7hr1_01_odBoxOk 2
      ⟨4459, 4474, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_53 :
    m7hr1_01_odBoxOk 2
      ⟨4474, 4489, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_54 :
    m7hr1_01_odBoxOk 2
      ⟨4489, 4504, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_55 :
    m7hr1_01_odBoxOk 2
      ⟨4504, 4519, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_56 :
    m7hr1_01_odBoxOk 2
      ⟨4519, 4534, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_57 :
    m7hr1_01_odBoxOk 2
      ⟨4534, 4549, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_58 :
    m7hr1_01_odBoxOk 2
      ⟨4549, 4564, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_59 :
    m7hr1_01_odBoxOk 2
      ⟨4564, 4579, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_60 :
    m7hr1_01_odBoxOk 2
      ⟨4579, 4594, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_61 :
    m7hr1_01_odBoxOk 2
      ⟨4594, 4609, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_62 :
    m7hr1_01_odBoxOk 2
      ⟨4609, 4624, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od2_g0_63 :
    m7hr1_01_odBoxOk 2
      ⟨4624, 4639, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m7hr1_01_od2_g0_boxes : List OddFastBox :=
  [⟨3679, 3694, 1024, 45, 14, 1, false⟩, ⟨3694, 3709, 1024, 45, 14, 1, false⟩,
   ⟨3709, 3724, 1024, 45, 14, 1, false⟩, ⟨3724, 3739, 1024, 45, 15, 1, false⟩,
   ⟨3739, 3754, 1024, 45, 15, 1, false⟩, ⟨3754, 3769, 1024, 45, 15, 1, false⟩,
   ⟨3769, 3784, 1024, 45, 15, 1, false⟩, ⟨3784, 3799, 1024, 45, 15, 1, false⟩,
   ⟨3799, 3814, 1024, 45, 15, 1, false⟩, ⟨3814, 3829, 1024, 45, 15, 1, false⟩,
   ⟨3829, 3844, 1024, 45, 15, 1, false⟩, ⟨3844, 3859, 1024, 45, 15, 1, false⟩,
   ⟨3859, 3874, 1024, 45, 15, 1, false⟩, ⟨3874, 3889, 1024, 45, 15, 1, false⟩,
   ⟨3889, 3904, 1024, 45, 15, 1, false⟩, ⟨3904, 3919, 1024, 45, 15, 1, false⟩,
   ⟨3919, 3934, 1024, 45, 15, 1, false⟩, ⟨3934, 3949, 1024, 45, 15, 1, false⟩,
   ⟨3949, 3964, 1024, 45, 15, 1, false⟩, ⟨3964, 3979, 1024, 45, 14, 1, false⟩,
   ⟨3979, 3994, 1024, 45, 14, 1, false⟩, ⟨3994, 4009, 1024, 45, 14, 1, false⟩,
   ⟨4009, 4024, 1024, 45, 14, 1, false⟩, ⟨4024, 4039, 1024, 45, 14, 1, false⟩,
   ⟨4039, 4054, 1024, 45, 14, 1, false⟩, ⟨4054, 4069, 1024, 45, 14, 1, false⟩,
   ⟨4069, 4084, 1024, 45, 14, 1, false⟩, ⟨4084, 4099, 1024, 45, 14, 1, false⟩,
   ⟨4099, 4114, 1024, 44, 14, 1, false⟩, ⟨4114, 4129, 1024, 44, 14, 1, false⟩,
   ⟨4129, 4144, 1024, 44, 14, 1, false⟩, ⟨4144, 4159, 1024, 44, 14, 1, false⟩,
   ⟨4159, 4174, 1024, 44, 14, 1, false⟩, ⟨4174, 4189, 1024, 44, 14, 1, false⟩,
   ⟨4189, 4204, 1024, 44, 14, 1, false⟩, ⟨4204, 4219, 1024, 44, 14, 1, false⟩,
   ⟨4219, 4234, 1024, 44, 14, 1, false⟩, ⟨4234, 4249, 1024, 44, 14, 1, false⟩,
   ⟨4249, 4264, 1024, 44, 14, 1, false⟩, ⟨4264, 4279, 1024, 44, 14, 1, false⟩,
   ⟨4279, 4294, 1024, 44, 14, 1, false⟩, ⟨4294, 4309, 1024, 44, 14, 1, false⟩,
   ⟨4309, 4324, 1024, 44, 14, 1, false⟩, ⟨4324, 4339, 1024, 44, 15, 1, false⟩,
   ⟨4339, 4354, 1024, 44, 15, 1, false⟩, ⟨4354, 4369, 1024, 44, 15, 1, false⟩,
   ⟨4369, 4384, 1024, 44, 14, 1, false⟩, ⟨4384, 4399, 1024, 44, 14, 1, false⟩,
   ⟨4399, 4414, 1024, 44, 14, 1, false⟩, ⟨4414, 4429, 1024, 44, 14, 1, false⟩,
   ⟨4429, 4444, 1024, 44, 14, 1, false⟩, ⟨4444, 4459, 1024, 44, 14, 1, false⟩,
   ⟨4459, 4474, 1024, 44, 14, 1, false⟩, ⟨4474, 4489, 1024, 44, 14, 1, false⟩,
   ⟨4489, 4504, 1024, 44, 14, 1, false⟩, ⟨4504, 4519, 1024, 44, 14, 1, false⟩,
   ⟨4519, 4534, 1024, 44, 13, 1, false⟩, ⟨4534, 4549, 1024, 44, 13, 1, false⟩,
   ⟨4549, 4564, 1024, 44, 13, 1, false⟩, ⟨4564, 4579, 1024, 44, 13, 1, false⟩,
   ⟨4579, 4594, 1024, 44, 13, 1, false⟩, ⟨4594, 4609, 1024, 44, 13, 1, false⟩,
   ⟨4609, 4624, 1024, 44, 13, 1, false⟩, ⟨4624, 4639, 1024, 44, 13, 1, false⟩]
private theorem m7hr1_01_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr1_01_pPos m7hr1_01_pNeg m7hr1_01_pPosCol m7hr1_01_pNegCol
      2054 2057 5466 5472 4000 2 48 1 4639 1024 3679 1024 m7hr1_01_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od2_g0_63 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr1_01_od2_g0 :
    OnRect 2054 2057 5466 5472 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr1_01_alpha 48 1 2
        3679 1024 4639 1024) :=
  m7hr1_01_gOddSeg 2 3679 1024 (by decide) 4639 1024 (by decide)
    m7hr1_01_od2_g0_boxes rfl m7hr1_01_od2_g0_ok

private theorem m7hr1_01_od3_g0_0 :
    m7hr1_01_odBoxOk 3
      ⟨4545, 4560, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_1 :
    m7hr1_01_odBoxOk 3
      ⟨4560, 4575, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_2 :
    m7hr1_01_odBoxOk 3
      ⟨4575, 4590, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_3 :
    m7hr1_01_odBoxOk 3
      ⟨4590, 4605, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_4 :
    m7hr1_01_odBoxOk 3
      ⟨4605, 4620, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_5 :
    m7hr1_01_odBoxOk 3
      ⟨9240, 9255, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_6 :
    m7hr1_01_odBoxOk 3
      ⟨9255, 9270, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_7 :
    m7hr1_01_odBoxOk 3
      ⟨9270, 9285, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_8 :
    m7hr1_01_odBoxOk 3
      ⟨9285, 9300, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_9 :
    m7hr1_01_odBoxOk 3
      ⟨9300, 9315, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_10 :
    m7hr1_01_odBoxOk 3
      ⟨9315, 9330, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_11 :
    m7hr1_01_odBoxOk 3
      ⟨9330, 9345, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_12 :
    m7hr1_01_odBoxOk 3
      ⟨9345, 9360, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_13 :
    m7hr1_01_odBoxOk 3
      ⟨9360, 9375, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_14 :
    m7hr1_01_odBoxOk 3
      ⟨9375, 9390, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_15 :
    m7hr1_01_odBoxOk 3
      ⟨9390, 9405, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_16 :
    m7hr1_01_odBoxOk 3
      ⟨9405, 9420, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_17 :
    m7hr1_01_odBoxOk 3
      ⟨4710, 4725, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_18 :
    m7hr1_01_odBoxOk 3
      ⟨4725, 4740, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_19 :
    m7hr1_01_odBoxOk 3
      ⟨4740, 4755, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_20 :
    m7hr1_01_odBoxOk 3
      ⟨4755, 4770, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_21 :
    m7hr1_01_odBoxOk 3
      ⟨4770, 4785, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_22 :
    m7hr1_01_odBoxOk 3
      ⟨4785, 4800, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_23 :
    m7hr1_01_odBoxOk 3
      ⟨4800, 4815, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_24 :
    m7hr1_01_odBoxOk 3
      ⟨4815, 4830, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_25 :
    m7hr1_01_odBoxOk 3
      ⟨4830, 4845, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_26 :
    m7hr1_01_odBoxOk 3
      ⟨4845, 4860, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_27 :
    m7hr1_01_odBoxOk 3
      ⟨4860, 4875, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_28 :
    m7hr1_01_odBoxOk 3
      ⟨4875, 4890, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_29 :
    m7hr1_01_odBoxOk 3
      ⟨4890, 4905, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_30 :
    m7hr1_01_odBoxOk 3
      ⟨4905, 4920, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_31 :
    m7hr1_01_odBoxOk 3
      ⟨4920, 4935, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_32 :
    m7hr1_01_odBoxOk 3
      ⟨4935, 4950, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_33 :
    m7hr1_01_odBoxOk 3
      ⟨4950, 4965, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_34 :
    m7hr1_01_odBoxOk 3
      ⟨4965, 4980, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_35 :
    m7hr1_01_odBoxOk 3
      ⟨4980, 4995, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_36 :
    m7hr1_01_odBoxOk 3
      ⟨4995, 5010, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od3_g0_37 :
    m7hr1_01_odBoxOk 3
      ⟨5010, 5025, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m7hr1_01_od3_g0_boxes : List OddFastBox :=
  [⟨4545, 4560, 1024, 44, 14, 1, true⟩, ⟨4560, 4575, 1024, 44, 14, 1, true⟩,
   ⟨4575, 4590, 1024, 44, 14, 1, true⟩, ⟨4590, 4605, 1024, 44, 14, 1, true⟩,
   ⟨4605, 4620, 1024, 44, 14, 1, true⟩, ⟨9240, 9255, 2048, 50, 14, 1, false⟩,
   ⟨9255, 9270, 2048, 50, 14, 1, false⟩, ⟨9270, 9285, 2048, 50, 14, 1, false⟩,
   ⟨9285, 9300, 2048, 50, 14, 1, false⟩, ⟨9300, 9315, 2048, 50, 13, 1, false⟩,
   ⟨9315, 9330, 2048, 50, 13, 1, false⟩, ⟨9330, 9345, 2048, 50, 13, 1, false⟩,
   ⟨9345, 9360, 2048, 50, 13, 1, false⟩, ⟨9360, 9375, 2048, 50, 13, 1, false⟩,
   ⟨9375, 9390, 2048, 50, 13, 1, false⟩, ⟨9390, 9405, 2048, 50, 13, 1, false⟩,
   ⟨9405, 9420, 2048, 50, 13, 1, false⟩, ⟨4710, 4725, 1024, 44, 16, 1, false⟩,
   ⟨4725, 4740, 1024, 44, 16, 1, false⟩, ⟨4740, 4755, 1024, 44, 15, 1, false⟩,
   ⟨4755, 4770, 1024, 44, 15, 1, false⟩, ⟨4770, 4785, 1024, 44, 14, 1, false⟩,
   ⟨4785, 4800, 1024, 44, 14, 1, false⟩, ⟨4800, 4815, 1024, 44, 14, 1, false⟩,
   ⟨4815, 4830, 1024, 44, 14, 1, false⟩, ⟨4830, 4845, 1024, 44, 14, 1, false⟩,
   ⟨4845, 4860, 1024, 44, 14, 1, false⟩, ⟨4860, 4875, 1024, 44, 14, 1, false⟩,
   ⟨4875, 4890, 1024, 44, 13, 1, false⟩, ⟨4890, 4905, 1024, 44, 13, 1, false⟩,
   ⟨4905, 4920, 1024, 44, 13, 1, false⟩, ⟨4920, 4935, 1024, 44, 13, 1, false⟩,
   ⟨4935, 4950, 1024, 44, 13, 1, false⟩, ⟨4950, 4965, 1024, 44, 13, 1, false⟩,
   ⟨4965, 4980, 1024, 44, 13, 1, false⟩, ⟨4980, 4995, 1024, 44, 13, 1, false⟩,
   ⟨4995, 5010, 1024, 44, 13, 1, false⟩, ⟨5010, 5025, 1024, 44, 12, 1, false⟩]
private theorem m7hr1_01_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr1_01_pPos m7hr1_01_pNeg m7hr1_01_pPosCol m7hr1_01_pNegCol
      2054 2057 5466 5472 4000 3 48 1 5025 1024 4545 1024 m7hr1_01_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od3_g0_37 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr1_01_od3_g0 :
    OnRect 2054 2057 5466 5472 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr1_01_alpha 48 1 3
        4545 1024 5025 1024) :=
  m7hr1_01_gOddSeg 3 4545 1024 (by decide) 5025 1024 (by decide)
    m7hr1_01_od3_g0_boxes rfl m7hr1_01_od3_g0_ok

private theorem m7hr1_01_od4_g0_0 :
    m7hr1_01_odBoxOk 4
      ⟨6233, 6249, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od4_g0_1 :
    m7hr1_01_odBoxOk 4
      ⟨6249, 6265, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m7hr1_01_od4_g0_boxes : List OddFastBox :=
  [⟨6233, 6249, 1024, 42, 12, 1, false⟩, ⟨6249, 6265, 1024, 42, 12, 1, false⟩]
private theorem m7hr1_01_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr1_01_pPos m7hr1_01_pNeg m7hr1_01_pPosCol m7hr1_01_pNegCol
      2054 2057 5466 5472 4000 4 48 1 6265 1024 6233 1024 m7hr1_01_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od4_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr1_01_od4_g0 :
    OnRect 2054 2057 5466 5472 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr1_01_alpha 48 1 4
        6233 1024 6265 1024) :=
  m7hr1_01_gOddSeg 4 6233 1024 (by decide) 6265 1024 (by decide)
    m7hr1_01_od4_g0_boxes rfl m7hr1_01_od4_g0_ok

private theorem m7hr1_01_od5_g0_0 :
    m7hr1_01_odBoxOk 5
      ⟨7085, 7109, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od5_g0_1 :
    m7hr1_01_odBoxOk 5
      ⟨7109, 7133, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od5_g0_2 :
    m7hr1_01_odBoxOk 5
      ⟨7133, 7157, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_01_od5_g0_3 :
    m7hr1_01_odBoxOk 5
      ⟨7157, 7181, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m7hr1_01_od5_g0_boxes : List OddFastBox :=
  [⟨7085, 7109, 1024, 42, 12, 1, false⟩, ⟨7109, 7133, 1024, 42, 12, 1, false⟩,
   ⟨7133, 7157, 1024, 42, 12, 1, false⟩, ⟨7157, 7181, 1024, 42, 12, 1, false⟩]
private theorem m7hr1_01_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr1_01_pPos m7hr1_01_pNeg m7hr1_01_pPosCol m7hr1_01_pNegCol
      2054 2057 5466 5472 4000 5 48 1 7181 1024 7085 1024 m7hr1_01_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_01_od5_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr1_01_od5_g0 :
    OnRect 2054 2057 5466 5472 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr1_01_alpha 48 1 5
        7085 1024 7181 1024) :=
  m7hr1_01_gOddSeg 5 7085 1024 (by decide) 7181 1024 (by decide)
    m7hr1_01_od5_g0_boxes rfl m7hr1_01_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
