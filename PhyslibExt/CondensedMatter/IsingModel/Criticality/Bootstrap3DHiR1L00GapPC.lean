/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Core

/-!
# Tile-level gap boxes for `hr1l_00` (windows the parent `pcp092` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem hr1l_00_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I hr1l_00_m11 hr1l_00_m12 hr1l_00_m22
      hr1l_00_m11Col hr1l_00_m12Col hr1l_00_m22Col
      hr1l_00_hsI hr1l_00_hσI hr1l_00_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2058 5472 5478 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 hr1l_00_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) hr1l_00_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    hr1l_00_m11 hr1l_00_m12 hr1l_00_m22
    hr1l_00_m11Col hr1l_00_m12Col hr1l_00_m22Col
    (by decide) (by decide) (by decide) hr1l_00_mat_ok
    hr1l_00_m11Col_ok hr1l_00_m12Col_ok hr1l_00_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem hr1l_00_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I hr1l_00_pPos hr1l_00_pNeg
      hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2058 5472 5478 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 hr1l_00_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : hr1l_00_δ0I.Mem s35_scale
      (((5472 + 5478 - (2057 + 2058) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : hr1l_00_hδI.Mem s35_scale
      (((5478 - 5472 + (2058 - 2057) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    hr1l_00_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    hr1l_00_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst hr1l_00_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT hr1l_00_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) hr1l_00_alpha
    (by decide) (by decide) (by decide) hpmT hrpT hr1l_00_psi_ok
    hr1l_00_pPosCol_ok hr1l_00_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem hr1l_00_ev6_g0_0 :
    hr1l_00_evBoxOk 6
      ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev6_g0_1 :
    hr1l_00_evBoxOk 6
      ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev6_g0_2 :
    hr1l_00_evBoxOk 6
      ⟨1795, 1796, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private def hr1l_00_ev6_g0_boxes : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 7, 1⟩, ⟨1793, 1795, 256, 21, 6, 1⟩, ⟨1795, 1796, 256, 25, 5, 1⟩]
private theorem hr1l_00_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      hr1l_00_m11 hr1l_00_m12 hr1l_00_m22
      hr1l_00_m11Col hr1l_00_m12Col hr1l_00_m22Col
      hr1l_00_hsI hr1l_00_hσI hr1l_00_heI
      6 48 1 1796 256 1792 256 hr1l_00_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) hr1l_00_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) hr1l_00_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) hr1l_00_ev6_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem hr1l_00_ev6_g0 :
    OnRect 2057 2058 5472 5478 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 hr1l_00_alpha 48 1 6
        1792 256 1796 256) :=
  hr1l_00_gEvenSeg 6 1792 256 (by decide) 1796 256 (by decide)
    hr1l_00_ev6_g0_boxes rfl hr1l_00_ev6_g0_ok

private theorem hr1l_00_od2_g0_0 :
    hr1l_00_odBoxOk 2
      ⟨3679, 3694, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_1 :
    hr1l_00_odBoxOk 2
      ⟨3694, 3709, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_2 :
    hr1l_00_odBoxOk 2
      ⟨3709, 3724, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_3 :
    hr1l_00_odBoxOk 2
      ⟨7448, 7463, 2048, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_4 :
    hr1l_00_odBoxOk 2
      ⟨7463, 7478, 2048, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_5 :
    hr1l_00_odBoxOk 2
      ⟨7478, 7493, 2048, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_6 :
    hr1l_00_odBoxOk 2
      ⟨7493, 7508, 2048, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_7 :
    hr1l_00_odBoxOk 2
      ⟨7508, 7523, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_8 :
    hr1l_00_odBoxOk 2
      ⟨7523, 7538, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_9 :
    hr1l_00_odBoxOk 2
      ⟨7538, 7553, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_10 :
    hr1l_00_odBoxOk 2
      ⟨7553, 7568, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_11 :
    hr1l_00_odBoxOk 2
      ⟨7568, 7583, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_12 :
    hr1l_00_odBoxOk 2
      ⟨7583, 7598, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_13 :
    hr1l_00_odBoxOk 2
      ⟨7598, 7613, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_14 :
    hr1l_00_odBoxOk 2
      ⟨7613, 7628, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_15 :
    hr1l_00_odBoxOk 2
      ⟨7628, 7643, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_16 :
    hr1l_00_odBoxOk 2
      ⟨7643, 7658, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_17 :
    hr1l_00_odBoxOk 2
      ⟨7658, 7673, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_18 :
    hr1l_00_odBoxOk 2
      ⟨7673, 7688, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_19 :
    hr1l_00_odBoxOk 2
      ⟨7688, 7703, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_20 :
    hr1l_00_odBoxOk 2
      ⟨7703, 7718, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_21 :
    hr1l_00_odBoxOk 2
      ⟨7718, 7733, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_22 :
    hr1l_00_odBoxOk 2
      ⟨7733, 7748, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_23 :
    hr1l_00_odBoxOk 2
      ⟨7748, 7763, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_24 :
    hr1l_00_odBoxOk 2
      ⟨7763, 7778, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_25 :
    hr1l_00_odBoxOk 2
      ⟨7778, 7793, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_26 :
    hr1l_00_odBoxOk 2
      ⟨7793, 7808, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_27 :
    hr1l_00_odBoxOk 2
      ⟨7808, 7823, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_28 :
    hr1l_00_odBoxOk 2
      ⟨7823, 7838, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_29 :
    hr1l_00_odBoxOk 2
      ⟨7838, 7853, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_30 :
    hr1l_00_odBoxOk 2
      ⟨7853, 7868, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_31 :
    hr1l_00_odBoxOk 2
      ⟨7868, 7883, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_32 :
    hr1l_00_odBoxOk 2
      ⟨7883, 7898, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_33 :
    hr1l_00_odBoxOk 2
      ⟨7898, 7913, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_34 :
    hr1l_00_odBoxOk 2
      ⟨7913, 7928, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_35 :
    hr1l_00_odBoxOk 2
      ⟨3964, 3979, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_36 :
    hr1l_00_odBoxOk 2
      ⟨3979, 3994, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_37 :
    hr1l_00_odBoxOk 2
      ⟨3994, 4009, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_38 :
    hr1l_00_odBoxOk 2
      ⟨4009, 4024, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_39 :
    hr1l_00_odBoxOk 2
      ⟨4024, 4039, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_40 :
    hr1l_00_odBoxOk 2
      ⟨4039, 4054, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_41 :
    hr1l_00_odBoxOk 2
      ⟨4054, 4069, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_42 :
    hr1l_00_odBoxOk 2
      ⟨4069, 4084, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_43 :
    hr1l_00_odBoxOk 2
      ⟨4084, 4099, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_44 :
    hr1l_00_odBoxOk 2
      ⟨4099, 4114, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_45 :
    hr1l_00_odBoxOk 2
      ⟨4114, 4129, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_46 :
    hr1l_00_odBoxOk 2
      ⟨4129, 4144, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_47 :
    hr1l_00_odBoxOk 2
      ⟨4144, 4159, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_48 :
    hr1l_00_odBoxOk 2
      ⟨4159, 4174, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_49 :
    hr1l_00_odBoxOk 2
      ⟨4174, 4189, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_50 :
    hr1l_00_odBoxOk 2
      ⟨4189, 4204, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_51 :
    hr1l_00_odBoxOk 2
      ⟨4204, 4219, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_52 :
    hr1l_00_odBoxOk 2
      ⟨4219, 4234, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_53 :
    hr1l_00_odBoxOk 2
      ⟨4234, 4249, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_54 :
    hr1l_00_odBoxOk 2
      ⟨4249, 4264, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_55 :
    hr1l_00_odBoxOk 2
      ⟨4264, 4279, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_56 :
    hr1l_00_odBoxOk 2
      ⟨4279, 4294, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_57 :
    hr1l_00_odBoxOk 2
      ⟨4294, 4309, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_58 :
    hr1l_00_odBoxOk 2
      ⟨4309, 4324, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_59 :
    hr1l_00_odBoxOk 2
      ⟨4324, 4339, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_60 :
    hr1l_00_odBoxOk 2
      ⟨4339, 4354, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_61 :
    hr1l_00_odBoxOk 2
      ⟨4354, 4369, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_62 :
    hr1l_00_odBoxOk 2
      ⟨4369, 4384, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_63 :
    hr1l_00_odBoxOk 2
      ⟨4384, 4399, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_64 :
    hr1l_00_odBoxOk 2
      ⟨4399, 4414, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_65 :
    hr1l_00_odBoxOk 2
      ⟨4414, 4429, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_66 :
    hr1l_00_odBoxOk 2
      ⟨4429, 4444, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_67 :
    hr1l_00_odBoxOk 2
      ⟨4444, 4459, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_68 :
    hr1l_00_odBoxOk 2
      ⟨4459, 4474, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_69 :
    hr1l_00_odBoxOk 2
      ⟨4474, 4489, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_70 :
    hr1l_00_odBoxOk 2
      ⟨4489, 4504, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_71 :
    hr1l_00_odBoxOk 2
      ⟨4504, 4519, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_72 :
    hr1l_00_odBoxOk 2
      ⟨4519, 4534, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_73 :
    hr1l_00_odBoxOk 2
      ⟨4534, 4549, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_74 :
    hr1l_00_odBoxOk 2
      ⟨4549, 4564, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_75 :
    hr1l_00_odBoxOk 2
      ⟨4564, 4579, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_76 :
    hr1l_00_odBoxOk 2
      ⟨4579, 4594, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_77 :
    hr1l_00_odBoxOk 2
      ⟨4594, 4609, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_78 :
    hr1l_00_odBoxOk 2
      ⟨4609, 4624, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_g0_79 :
    hr1l_00_odBoxOk 2
      ⟨4624, 4639, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def hr1l_00_od2_g0_boxes : List OddFastBox :=
  [⟨3679, 3694, 1024, 45, 14, 1, false⟩, ⟨3694, 3709, 1024, 45, 15, 1, false⟩,
   ⟨3709, 3724, 1024, 45, 15, 1, false⟩, ⟨7448, 7463, 2048, 51, 13, 1, false⟩,
   ⟨7463, 7478, 2048, 51, 13, 1, false⟩, ⟨7478, 7493, 2048, 51, 13, 1, false⟩,
   ⟨7493, 7508, 2048, 51, 13, 1, false⟩, ⟨7508, 7523, 2048, 51, 14, 1, false⟩,
   ⟨7523, 7538, 2048, 51, 14, 1, false⟩, ⟨7538, 7553, 2048, 51, 14, 1, false⟩,
   ⟨7553, 7568, 2048, 51, 14, 1, false⟩, ⟨7568, 7583, 2048, 51, 14, 1, false⟩,
   ⟨7583, 7598, 2048, 51, 14, 1, false⟩, ⟨7598, 7613, 2048, 51, 14, 1, false⟩,
   ⟨7613, 7628, 2048, 51, 14, 1, false⟩, ⟨7628, 7643, 2048, 51, 14, 1, false⟩,
   ⟨7643, 7658, 2048, 51, 14, 1, false⟩, ⟨7658, 7673, 2048, 51, 14, 1, false⟩,
   ⟨7673, 7688, 2048, 51, 14, 1, false⟩, ⟨7688, 7703, 2048, 51, 14, 1, false⟩,
   ⟨7703, 7718, 2048, 51, 14, 1, false⟩, ⟨7718, 7733, 2048, 51, 14, 1, false⟩,
   ⟨7733, 7748, 2048, 51, 14, 1, false⟩, ⟨7748, 7763, 2048, 51, 14, 1, false⟩,
   ⟨7763, 7778, 2048, 51, 14, 1, false⟩, ⟨7778, 7793, 2048, 51, 14, 1, false⟩,
   ⟨7793, 7808, 2048, 51, 14, 1, false⟩, ⟨7808, 7823, 2048, 51, 14, 1, false⟩,
   ⟨7823, 7838, 2048, 51, 14, 1, false⟩, ⟨7838, 7853, 2048, 51, 14, 1, false⟩,
   ⟨7853, 7868, 2048, 51, 14, 1, false⟩, ⟨7868, 7883, 2048, 51, 14, 1, false⟩,
   ⟨7883, 7898, 2048, 51, 14, 1, false⟩, ⟨7898, 7913, 2048, 51, 14, 1, false⟩,
   ⟨7913, 7928, 2048, 51, 14, 1, false⟩, ⟨3964, 3979, 1024, 45, 16, 1, false⟩,
   ⟨3979, 3994, 1024, 45, 15, 1, false⟩, ⟨3994, 4009, 1024, 45, 15, 1, false⟩,
   ⟨4009, 4024, 1024, 45, 15, 1, false⟩, ⟨4024, 4039, 1024, 45, 15, 1, false⟩,
   ⟨4039, 4054, 1024, 45, 15, 1, false⟩, ⟨4054, 4069, 1024, 45, 15, 1, false⟩,
   ⟨4069, 4084, 1024, 45, 15, 1, false⟩, ⟨4084, 4099, 1024, 45, 15, 1, false⟩,
   ⟨4099, 4114, 1024, 44, 15, 1, false⟩, ⟨4114, 4129, 1024, 44, 15, 1, false⟩,
   ⟨4129, 4144, 1024, 44, 15, 1, false⟩, ⟨4144, 4159, 1024, 44, 14, 1, false⟩,
   ⟨4159, 4174, 1024, 44, 14, 1, false⟩, ⟨4174, 4189, 1024, 44, 14, 1, false⟩,
   ⟨4189, 4204, 1024, 44, 14, 1, false⟩, ⟨4204, 4219, 1024, 44, 14, 1, false⟩,
   ⟨4219, 4234, 1024, 44, 14, 1, false⟩, ⟨4234, 4249, 1024, 44, 14, 1, false⟩,
   ⟨4249, 4264, 1024, 44, 14, 1, false⟩, ⟨4264, 4279, 1024, 44, 15, 1, false⟩,
   ⟨4279, 4294, 1024, 44, 15, 1, false⟩, ⟨4294, 4309, 1024, 44, 15, 1, false⟩,
   ⟨4309, 4324, 1024, 44, 15, 1, false⟩, ⟨4324, 4339, 1024, 44, 15, 1, false⟩,
   ⟨4339, 4354, 1024, 44, 14, 1, false⟩, ⟨4354, 4369, 1024, 44, 14, 1, false⟩,
   ⟨4369, 4384, 1024, 44, 14, 1, false⟩, ⟨4384, 4399, 1024, 44, 14, 1, false⟩,
   ⟨4399, 4414, 1024, 44, 14, 1, false⟩, ⟨4414, 4429, 1024, 44, 14, 1, false⟩,
   ⟨4429, 4444, 1024, 44, 14, 1, false⟩, ⟨4444, 4459, 1024, 44, 14, 1, false⟩,
   ⟨4459, 4474, 1024, 44, 14, 1, false⟩, ⟨4474, 4489, 1024, 44, 14, 1, false⟩,
   ⟨4489, 4504, 1024, 44, 13, 1, false⟩, ⟨4504, 4519, 1024, 44, 13, 1, false⟩,
   ⟨4519, 4534, 1024, 44, 13, 1, false⟩, ⟨4534, 4549, 1024, 44, 13, 1, false⟩,
   ⟨4549, 4564, 1024, 44, 13, 1, false⟩, ⟨4564, 4579, 1024, 44, 13, 1, false⟩,
   ⟨4579, 4594, 1024, 44, 13, 1, false⟩, ⟨4594, 4609, 1024, 44, 13, 1, false⟩,
   ⟨4609, 4624, 1024, 44, 13, 1, false⟩, ⟨4624, 4639, 1024, 44, 13, 1, false⟩]
private theorem hr1l_00_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 2 48 1 4639 1024 3679 1024 hr1l_00_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od2_g0_79 <|
  checkOddSegFast_nil (by decide)

private theorem hr1l_00_od2_g0 :
    OnRect 2057 2058 5472 5478 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 hr1l_00_alpha 48 1 2
        3679 1024 4639 1024) :=
  hr1l_00_gOddSeg 2 3679 1024 (by decide) 4639 1024 (by decide)
    hr1l_00_od2_g0_boxes rfl hr1l_00_od2_g0_ok

private theorem hr1l_00_od3_g0_0 :
    hr1l_00_odBoxOk 3
      ⟨4545, 4560, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_1 :
    hr1l_00_odBoxOk 3
      ⟨4560, 4575, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_2 :
    hr1l_00_odBoxOk 3
      ⟨4575, 4590, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_3 :
    hr1l_00_odBoxOk 3
      ⟨4590, 4605, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_4 :
    hr1l_00_odBoxOk 3
      ⟨4605, 4620, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_5 :
    hr1l_00_odBoxOk 3
      ⟨9240, 9255, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_6 :
    hr1l_00_odBoxOk 3
      ⟨9255, 9270, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_7 :
    hr1l_00_odBoxOk 3
      ⟨9270, 9285, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_8 :
    hr1l_00_odBoxOk 3
      ⟨9285, 9300, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_9 :
    hr1l_00_odBoxOk 3
      ⟨9300, 9315, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_10 :
    hr1l_00_odBoxOk 3
      ⟨9315, 9330, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_11 :
    hr1l_00_odBoxOk 3
      ⟨9330, 9345, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_12 :
    hr1l_00_odBoxOk 3
      ⟨9345, 9360, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_13 :
    hr1l_00_odBoxOk 3
      ⟨9360, 9375, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_14 :
    hr1l_00_odBoxOk 3
      ⟨9375, 9390, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_15 :
    hr1l_00_odBoxOk 3
      ⟨9390, 9405, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_16 :
    hr1l_00_odBoxOk 3
      ⟨9405, 9420, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_17 :
    hr1l_00_odBoxOk 3
      ⟨4710, 4725, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_18 :
    hr1l_00_odBoxOk 3
      ⟨4725, 4740, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_19 :
    hr1l_00_odBoxOk 3
      ⟨4740, 4755, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_20 :
    hr1l_00_odBoxOk 3
      ⟨4755, 4770, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_21 :
    hr1l_00_odBoxOk 3
      ⟨4770, 4785, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_22 :
    hr1l_00_odBoxOk 3
      ⟨4785, 4800, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_23 :
    hr1l_00_odBoxOk 3
      ⟨4800, 4815, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_24 :
    hr1l_00_odBoxOk 3
      ⟨4815, 4830, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_25 :
    hr1l_00_odBoxOk 3
      ⟨4830, 4845, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_26 :
    hr1l_00_odBoxOk 3
      ⟨4845, 4860, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_27 :
    hr1l_00_odBoxOk 3
      ⟨4860, 4875, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_28 :
    hr1l_00_odBoxOk 3
      ⟨4875, 4890, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_29 :
    hr1l_00_odBoxOk 3
      ⟨4890, 4905, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_30 :
    hr1l_00_odBoxOk 3
      ⟨4905, 4920, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_31 :
    hr1l_00_odBoxOk 3
      ⟨4920, 4935, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_32 :
    hr1l_00_odBoxOk 3
      ⟨4935, 4950, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_33 :
    hr1l_00_odBoxOk 3
      ⟨4950, 4965, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_34 :
    hr1l_00_odBoxOk 3
      ⟨4965, 4980, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_35 :
    hr1l_00_odBoxOk 3
      ⟨4980, 4995, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_36 :
    hr1l_00_odBoxOk 3
      ⟨4995, 5010, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_g0_37 :
    hr1l_00_odBoxOk 3
      ⟨5010, 5025, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def hr1l_00_od3_g0_boxes : List OddFastBox :=
  [⟨4545, 4560, 1024, 44, 13, 1, true⟩, ⟨4560, 4575, 1024, 44, 13, 1, true⟩,
   ⟨4575, 4590, 1024, 44, 14, 1, true⟩, ⟨4590, 4605, 1024, 44, 14, 1, true⟩,
   ⟨4605, 4620, 1024, 44, 14, 1, true⟩, ⟨9240, 9255, 2048, 50, 13, 1, false⟩,
   ⟨9255, 9270, 2048, 50, 13, 1, false⟩, ⟨9270, 9285, 2048, 50, 13, 1, false⟩,
   ⟨9285, 9300, 2048, 50, 13, 1, false⟩, ⟨9300, 9315, 2048, 50, 13, 1, false⟩,
   ⟨9315, 9330, 2048, 50, 13, 1, false⟩, ⟨9330, 9345, 2048, 50, 13, 1, false⟩,
   ⟨9345, 9360, 2048, 50, 13, 1, false⟩, ⟨9360, 9375, 2048, 50, 13, 1, false⟩,
   ⟨9375, 9390, 2048, 50, 13, 1, false⟩, ⟨9390, 9405, 2048, 50, 13, 1, false⟩,
   ⟨9405, 9420, 2048, 50, 13, 1, false⟩, ⟨4710, 4725, 1024, 44, 16, 1, false⟩,
   ⟨4725, 4740, 1024, 44, 16, 1, false⟩, ⟨4740, 4755, 1024, 44, 15, 1, false⟩,
   ⟨4755, 4770, 1024, 44, 15, 1, false⟩, ⟨4770, 4785, 1024, 44, 14, 1, false⟩,
   ⟨4785, 4800, 1024, 44, 14, 1, false⟩, ⟨4800, 4815, 1024, 44, 14, 1, false⟩,
   ⟨4815, 4830, 1024, 44, 14, 1, false⟩, ⟨4830, 4845, 1024, 44, 14, 1, false⟩,
   ⟨4845, 4860, 1024, 44, 14, 1, false⟩, ⟨4860, 4875, 1024, 44, 14, 1, false⟩,
   ⟨4875, 4890, 1024, 44, 14, 1, false⟩, ⟨4890, 4905, 1024, 44, 14, 1, false⟩,
   ⟨4905, 4920, 1024, 44, 14, 1, false⟩, ⟨4920, 4935, 1024, 44, 14, 1, false⟩,
   ⟨4935, 4950, 1024, 44, 13, 1, false⟩, ⟨4950, 4965, 1024, 44, 13, 1, false⟩,
   ⟨4965, 4980, 1024, 44, 13, 1, false⟩, ⟨4980, 4995, 1024, 44, 13, 1, false⟩,
   ⟨4995, 5010, 1024, 44, 13, 1, false⟩, ⟨5010, 5025, 1024, 44, 13, 1, false⟩]
private theorem hr1l_00_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 3 48 1 5025 1024 4545 1024 hr1l_00_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od3_g0_37 <|
  checkOddSegFast_nil (by decide)

private theorem hr1l_00_od3_g0 :
    OnRect 2057 2058 5472 5478 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 hr1l_00_alpha 48 1 3
        4545 1024 5025 1024) :=
  hr1l_00_gOddSeg 3 4545 1024 (by decide) 5025 1024 (by decide)
    hr1l_00_od3_g0_boxes rfl hr1l_00_od3_g0_ok

private theorem hr1l_00_od4_g0_0 :
    hr1l_00_odBoxOk 4
      ⟨6233, 6249, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od4_g0_1 :
    hr1l_00_odBoxOk 4
      ⟨6249, 6265, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def hr1l_00_od4_g0_boxes : List OddFastBox :=
  [⟨6233, 6249, 1024, 42, 12, 1, false⟩, ⟨6249, 6265, 1024, 42, 12, 1, false⟩]
private theorem hr1l_00_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 4 48 1 6265 1024 6233 1024 hr1l_00_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od4_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem hr1l_00_od4_g0 :
    OnRect 2057 2058 5472 5478 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 hr1l_00_alpha 48 1 4
        6233 1024 6265 1024) :=
  hr1l_00_gOddSeg 4 6233 1024 (by decide) 6265 1024 (by decide)
    hr1l_00_od4_g0_boxes rfl hr1l_00_od4_g0_ok

private theorem hr1l_00_od5_g0_0 :
    hr1l_00_odBoxOk 5
      ⟨7085, 7109, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_g0_1 :
    hr1l_00_odBoxOk 5
      ⟨7109, 7133, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_g0_2 :
    hr1l_00_odBoxOk 5
      ⟨7133, 7157, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_g0_3 :
    hr1l_00_odBoxOk 5
      ⟨7157, 7181, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def hr1l_00_od5_g0_boxes : List OddFastBox :=
  [⟨7085, 7109, 1024, 42, 13, 1, false⟩, ⟨7109, 7133, 1024, 42, 14, 1, false⟩,
   ⟨7133, 7157, 1024, 42, 14, 1, false⟩, ⟨7157, 7181, 1024, 42, 13, 1, false⟩]
private theorem hr1l_00_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 5 48 1 7181 1024 7085 1024 hr1l_00_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) hr1l_00_od5_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem hr1l_00_od5_g0 :
    OnRect 2057 2058 5472 5478 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 hr1l_00_alpha 48 1 5
        7085 1024 7181 1024) :=
  hr1l_00_gOddSeg 5 7085 1024 (by decide) 7181 1024 (by decide)
    hr1l_00_od5_g0_boxes rfl hr1l_00_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
