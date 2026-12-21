/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR104bCore

/-!
# Tile-level gap boxes for `m7hr1_04b` (windows the parent `pcp092` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7hr1_04b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7hr1_04b_m11 m7hr1_04b_m12 m7hr1_04b_m22
      m7hr1_04b_m11Col m7hr1_04b_m12Col m7hr1_04b_m22Col
      m7hr1_04b_hsI m7hr1_04b_hσI m7hr1_04b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 5469 5472 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7hr1_04b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7hr1_04b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7hr1_04b_m11 m7hr1_04b_m12 m7hr1_04b_m22
    m7hr1_04b_m11Col m7hr1_04b_m12Col m7hr1_04b_m22Col
    (by decide) (by decide) (by decide) m7hr1_04b_mat_ok
    m7hr1_04b_m11Col_ok m7hr1_04b_m12Col_ok m7hr1_04b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7hr1_04b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7hr1_04b_pPos m7hr1_04b_pNeg
      m7hr1_04b_pPosCol m7hr1_04b_pNegCol
      2057 2060 5469 5472 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 5469 5472 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr1_04b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7hr1_04b_δ0I.Mem s35_scale
      (((5469 + 5472 - (2057 + 2060) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7hr1_04b_hδI.Mem s35_scale
      (((5472 - 5469 + (2060 - 2057) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7hr1_04b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7hr1_04b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7hr1_04b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7hr1_04b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7hr1_04b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7hr1_04b_psi_ok
    m7hr1_04b_pPosCol_ok m7hr1_04b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7hr1_04b_ev6_g0_0 :
    m7hr1_04b_evBoxOk 6
      ⟨3584, 3585, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev6_g0_1 :
    m7hr1_04b_evBoxOk 6
      ⟨3585, 3587, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev6_g0_2 :
    m7hr1_04b_evBoxOk 6
      ⟨3587, 3591, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev6_g0_3 :
    m7hr1_04b_evBoxOk 6
      ⟨3591, 3592, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private def m7hr1_04b_ev6_g0_boxes : List EvenFastBox :=
  [⟨3584, 3585, 512, 25, 7, 1⟩, ⟨3585, 3587, 512, 25, 6, 1⟩, ⟨3587, 3591, 512, 21, 6, 1⟩,
   ⟨3591, 3592, 512, 25, 5, 1⟩]
private theorem m7hr1_04b_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_m11 m7hr1_04b_m12 m7hr1_04b_m22
      m7hr1_04b_m11Col m7hr1_04b_m12Col m7hr1_04b_m22Col
      m7hr1_04b_hsI m7hr1_04b_hσI m7hr1_04b_heI
      6 48 1 3592 512 3584 512 m7hr1_04b_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7hr1_04b_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hr1_04b_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hr1_04b_ev6_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m7hr1_04b_ev6_g0_3 <|
  checkEvenSegFast_nil (by decide)

private theorem m7hr1_04b_ev6_g0 :
    OnRect 2057 2060 5469 5472 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7hr1_04b_alpha 48 1 6
        3584 512 3592 512) :=
  m7hr1_04b_gEvenSeg 6 3584 512 (by decide) 3592 512 (by decide)
    m7hr1_04b_ev6_g0_boxes rfl m7hr1_04b_ev6_g0_ok

private theorem m7hr1_04b_od2_g0_0 :
    m7hr1_04b_odBoxOk 2
      ⟨3679, 3694, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_1 :
    m7hr1_04b_odBoxOk 2
      ⟨3694, 3709, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_2 :
    m7hr1_04b_odBoxOk 2
      ⟨7418, 7433, 2048, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_3 :
    m7hr1_04b_odBoxOk 2
      ⟨7433, 7448, 2048, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_4 :
    m7hr1_04b_odBoxOk 2
      ⟨7448, 7463, 2048, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_5 :
    m7hr1_04b_odBoxOk 2
      ⟨7463, 7478, 2048, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_6 :
    m7hr1_04b_odBoxOk 2
      ⟨7478, 7493, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_7 :
    m7hr1_04b_odBoxOk 2
      ⟨7493, 7508, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_8 :
    m7hr1_04b_odBoxOk 2
      ⟨7508, 7523, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_9 :
    m7hr1_04b_odBoxOk 2
      ⟨7523, 7538, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_10 :
    m7hr1_04b_odBoxOk 2
      ⟨7538, 7553, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_11 :
    m7hr1_04b_odBoxOk 2
      ⟨7553, 7568, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_12 :
    m7hr1_04b_odBoxOk 2
      ⟨7568, 7583, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_13 :
    m7hr1_04b_odBoxOk 2
      ⟨7583, 7598, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_14 :
    m7hr1_04b_odBoxOk 2
      ⟨7598, 7613, 2048, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_15 :
    m7hr1_04b_odBoxOk 2
      ⟨7613, 7628, 2048, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_16 :
    m7hr1_04b_odBoxOk 2
      ⟨7628, 7643, 2048, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_17 :
    m7hr1_04b_odBoxOk 2
      ⟨7643, 7658, 2048, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_18 :
    m7hr1_04b_odBoxOk 2
      ⟨7658, 7673, 2048, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_19 :
    m7hr1_04b_odBoxOk 2
      ⟨7673, 7688, 2048, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_20 :
    m7hr1_04b_odBoxOk 2
      ⟨7688, 7703, 2048, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_21 :
    m7hr1_04b_odBoxOk 2
      ⟨7703, 7718, 2048, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_22 :
    m7hr1_04b_odBoxOk 2
      ⟨7718, 7733, 2048, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_23 :
    m7hr1_04b_odBoxOk 2
      ⟨7733, 7748, 2048, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_24 :
    m7hr1_04b_odBoxOk 2
      ⟨7748, 7763, 2048, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_25 :
    m7hr1_04b_odBoxOk 2
      ⟨7763, 7778, 2048, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_26 :
    m7hr1_04b_odBoxOk 2
      ⟨7778, 7793, 2048, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_27 :
    m7hr1_04b_odBoxOk 2
      ⟨7793, 7808, 2048, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_28 :
    m7hr1_04b_odBoxOk 2
      ⟨7808, 7823, 2048, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_29 :
    m7hr1_04b_odBoxOk 2
      ⟨7823, 7838, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_30 :
    m7hr1_04b_odBoxOk 2
      ⟨7838, 7853, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_31 :
    m7hr1_04b_odBoxOk 2
      ⟨7853, 7868, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_32 :
    m7hr1_04b_odBoxOk 2
      ⟨7868, 7883, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_33 :
    m7hr1_04b_odBoxOk 2
      ⟨7883, 7898, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_34 :
    m7hr1_04b_odBoxOk 2
      ⟨7898, 7913, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_35 :
    m7hr1_04b_odBoxOk 2
      ⟨7913, 7928, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_36 :
    m7hr1_04b_odBoxOk 2
      ⟨7928, 7943, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_37 :
    m7hr1_04b_odBoxOk 2
      ⟨7943, 7958, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_38 :
    m7hr1_04b_odBoxOk 2
      ⟨7958, 7973, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_39 :
    m7hr1_04b_odBoxOk 2
      ⟨7973, 7988, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_40 :
    m7hr1_04b_odBoxOk 2
      ⟨7988, 8003, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_41 :
    m7hr1_04b_odBoxOk 2
      ⟨8003, 8018, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_42 :
    m7hr1_04b_odBoxOk 2
      ⟨8018, 8033, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_43 :
    m7hr1_04b_odBoxOk 2
      ⟨8033, 8048, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_44 :
    m7hr1_04b_odBoxOk 2
      ⟨8048, 8063, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_45 :
    m7hr1_04b_odBoxOk 2
      ⟨8063, 8078, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_46 :
    m7hr1_04b_odBoxOk 2
      ⟨8078, 8093, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_47 :
    m7hr1_04b_odBoxOk 2
      ⟨8093, 8108, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_48 :
    m7hr1_04b_odBoxOk 2
      ⟨8108, 8123, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_49 :
    m7hr1_04b_odBoxOk 2
      ⟨8123, 8138, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_50 :
    m7hr1_04b_odBoxOk 2
      ⟨8138, 8153, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_51 :
    m7hr1_04b_odBoxOk 2
      ⟨8153, 8168, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_52 :
    m7hr1_04b_odBoxOk 2
      ⟨8168, 8183, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_53 :
    m7hr1_04b_odBoxOk 2
      ⟨8183, 8198, 2048, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_54 :
    m7hr1_04b_odBoxOk 2
      ⟨8198, 8213, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_55 :
    m7hr1_04b_odBoxOk 2
      ⟨8213, 8228, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_56 :
    m7hr1_04b_odBoxOk 2
      ⟨8228, 8243, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_57 :
    m7hr1_04b_odBoxOk 2
      ⟨8243, 8258, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_58 :
    m7hr1_04b_odBoxOk 2
      ⟨8258, 8273, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_59 :
    m7hr1_04b_odBoxOk 2
      ⟨8273, 8288, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_60 :
    m7hr1_04b_odBoxOk 2
      ⟨8288, 8303, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_61 :
    m7hr1_04b_odBoxOk 2
      ⟨8303, 8318, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_62 :
    m7hr1_04b_odBoxOk 2
      ⟨8318, 8333, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_63 :
    m7hr1_04b_odBoxOk 2
      ⟨8333, 8348, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_64 :
    m7hr1_04b_odBoxOk 2
      ⟨8348, 8363, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_65 :
    m7hr1_04b_odBoxOk 2
      ⟨8363, 8378, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_66 :
    m7hr1_04b_odBoxOk 2
      ⟨8378, 8393, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_67 :
    m7hr1_04b_odBoxOk 2
      ⟨8393, 8408, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_68 :
    m7hr1_04b_odBoxOk 2
      ⟨8408, 8423, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_69 :
    m7hr1_04b_odBoxOk 2
      ⟨8423, 8438, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_70 :
    m7hr1_04b_odBoxOk 2
      ⟨8438, 8453, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_71 :
    m7hr1_04b_odBoxOk 2
      ⟨8453, 8468, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_72 :
    m7hr1_04b_odBoxOk 2
      ⟨8468, 8483, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_73 :
    m7hr1_04b_odBoxOk 2
      ⟨8483, 8498, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_74 :
    m7hr1_04b_odBoxOk 2
      ⟨8498, 8513, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_75 :
    m7hr1_04b_odBoxOk 2
      ⟨8513, 8528, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_76 :
    m7hr1_04b_odBoxOk 2
      ⟨8528, 8543, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_77 :
    m7hr1_04b_odBoxOk 2
      ⟨8543, 8558, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_78 :
    m7hr1_04b_odBoxOk 2
      ⟨8558, 8573, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_79 :
    m7hr1_04b_odBoxOk 2
      ⟨8573, 8588, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_80 :
    m7hr1_04b_odBoxOk 2
      ⟨8588, 8603, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_81 :
    m7hr1_04b_odBoxOk 2
      ⟨8603, 8618, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_82 :
    m7hr1_04b_odBoxOk 2
      ⟨8618, 8633, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_83 :
    m7hr1_04b_odBoxOk 2
      ⟨8633, 8648, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_84 :
    m7hr1_04b_odBoxOk 2
      ⟨8648, 8663, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_85 :
    m7hr1_04b_odBoxOk 2
      ⟨8663, 8678, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_86 :
    m7hr1_04b_odBoxOk 2
      ⟨8678, 8693, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_87 :
    m7hr1_04b_odBoxOk 2
      ⟨8693, 8708, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_88 :
    m7hr1_04b_odBoxOk 2
      ⟨8708, 8723, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_89 :
    m7hr1_04b_odBoxOk 2
      ⟨8723, 8738, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_90 :
    m7hr1_04b_odBoxOk 2
      ⟨8738, 8753, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_91 :
    m7hr1_04b_odBoxOk 2
      ⟨8753, 8768, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_92 :
    m7hr1_04b_odBoxOk 2
      ⟨8768, 8783, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_93 :
    m7hr1_04b_odBoxOk 2
      ⟨8783, 8798, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_94 :
    m7hr1_04b_odBoxOk 2
      ⟨8798, 8813, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_95 :
    m7hr1_04b_odBoxOk 2
      ⟨8813, 8828, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_96 :
    m7hr1_04b_odBoxOk 2
      ⟨8828, 8843, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_97 :
    m7hr1_04b_odBoxOk 2
      ⟨8843, 8858, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_98 :
    m7hr1_04b_odBoxOk 2
      ⟨8858, 8873, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_99 :
    m7hr1_04b_odBoxOk 2
      ⟨8873, 8888, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_100 :
    m7hr1_04b_odBoxOk 2
      ⟨8888, 8903, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_101 :
    m7hr1_04b_odBoxOk 2
      ⟨8903, 8918, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_102 :
    m7hr1_04b_odBoxOk 2
      ⟨8918, 8933, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_103 :
    m7hr1_04b_odBoxOk 2
      ⟨8933, 8948, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_104 :
    m7hr1_04b_odBoxOk 2
      ⟨8948, 8963, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_105 :
    m7hr1_04b_odBoxOk 2
      ⟨8963, 8978, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_106 :
    m7hr1_04b_odBoxOk 2
      ⟨8978, 8993, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_107 :
    m7hr1_04b_odBoxOk 2
      ⟨8993, 9023, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_108 :
    m7hr1_04b_odBoxOk 2
      ⟨9023, 9053, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_109 :
    m7hr1_04b_odBoxOk 2
      ⟨9053, 9083, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_110 :
    m7hr1_04b_odBoxOk 2
      ⟨9083, 9113, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_111 :
    m7hr1_04b_odBoxOk 2
      ⟨9113, 9143, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_112 :
    m7hr1_04b_odBoxOk 2
      ⟨9143, 9173, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_113 :
    m7hr1_04b_odBoxOk 2
      ⟨9173, 9203, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_114 :
    m7hr1_04b_odBoxOk 2
      ⟨9203, 9233, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_115 :
    m7hr1_04b_odBoxOk 2
      ⟨18466, 18511, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od2_g0_116 :
    m7hr1_04b_odBoxOk 2
      ⟨18511, 18556, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m7hr1_04b_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3679, 3694, 1024, 45, 15, 1, false⟩, ⟨3694, 3709, 1024, 45, 15, 1, false⟩,
   ⟨7418, 7433, 2048, 51, 13, 1, false⟩, ⟨7433, 7448, 2048, 51, 13, 1, false⟩,
   ⟨7448, 7463, 2048, 51, 13, 1, false⟩, ⟨7463, 7478, 2048, 51, 13, 1, false⟩,
   ⟨7478, 7493, 2048, 51, 14, 1, false⟩, ⟨7493, 7508, 2048, 51, 14, 1, false⟩,
   ⟨7508, 7523, 2048, 51, 14, 1, false⟩, ⟨7523, 7538, 2048, 51, 14, 1, false⟩,
   ⟨7538, 7553, 2048, 51, 14, 1, false⟩, ⟨7553, 7568, 2048, 51, 14, 1, false⟩,
   ⟨7568, 7583, 2048, 51, 14, 1, false⟩, ⟨7583, 7598, 2048, 51, 14, 1, false⟩,
   ⟨7598, 7613, 2048, 51, 15, 1, false⟩, ⟨7613, 7628, 2048, 51, 15, 1, false⟩,
   ⟨7628, 7643, 2048, 51, 15, 1, false⟩, ⟨7643, 7658, 2048, 51, 15, 1, false⟩,
   ⟨7658, 7673, 2048, 51, 15, 1, false⟩, ⟨7673, 7688, 2048, 51, 15, 1, false⟩,
   ⟨7688, 7703, 2048, 51, 15, 1, false⟩, ⟨7703, 7718, 2048, 51, 15, 1, false⟩,
   ⟨7718, 7733, 2048, 51, 15, 1, false⟩, ⟨7733, 7748, 2048, 51, 15, 1, false⟩,
   ⟨7748, 7763, 2048, 51, 15, 1, false⟩, ⟨7763, 7778, 2048, 51, 15, 1, false⟩,
   ⟨7778, 7793, 2048, 51, 15, 1, false⟩, ⟨7793, 7808, 2048, 51, 15, 1, false⟩,
   ⟨7808, 7823, 2048, 51, 15, 1, false⟩, ⟨7823, 7838, 2048, 51, 14, 1, false⟩,
   ⟨7838, 7853, 2048, 51, 14, 1, false⟩, ⟨7853, 7868, 2048, 51, 14, 1, false⟩,
   ⟨7868, 7883, 2048, 51, 14, 1, false⟩, ⟨7883, 7898, 2048, 51, 14, 1, false⟩,
   ⟨7898, 7913, 2048, 51, 14, 1, false⟩, ⟨7913, 7928, 2048, 51, 14, 1, false⟩,
   ⟨7928, 7943, 2048, 51, 14, 1, false⟩, ⟨7943, 7958, 2048, 51, 14, 1, false⟩,
   ⟨7958, 7973, 2048, 51, 14, 1, false⟩, ⟨7973, 7988, 2048, 51, 14, 1, false⟩,
   ⟨7988, 8003, 2048, 51, 14, 1, false⟩, ⟨8003, 8018, 2048, 51, 14, 1, false⟩,
   ⟨8018, 8033, 2048, 51, 14, 1, false⟩, ⟨8033, 8048, 2048, 51, 14, 1, false⟩,
   ⟨8048, 8063, 2048, 51, 14, 1, false⟩, ⟨8063, 8078, 2048, 51, 14, 1, false⟩,
   ⟨8078, 8093, 2048, 51, 14, 1, false⟩, ⟨8093, 8108, 2048, 51, 14, 1, false⟩,
   ⟨8108, 8123, 2048, 51, 14, 1, false⟩, ⟨8123, 8138, 2048, 51, 14, 1, false⟩,
   ⟨8138, 8153, 2048, 51, 14, 1, false⟩, ⟨8153, 8168, 2048, 51, 14, 1, false⟩,
   ⟨8168, 8183, 2048, 51, 14, 1, false⟩, ⟨8183, 8198, 2048, 51, 14, 1, false⟩,
   ⟨8198, 8213, 2048, 50, 14, 1, false⟩, ⟨8213, 8228, 2048, 50, 14, 1, false⟩,
   ⟨8228, 8243, 2048, 50, 14, 1, false⟩, ⟨8243, 8258, 2048, 50, 14, 1, false⟩,
   ⟨8258, 8273, 2048, 50, 14, 1, false⟩, ⟨8273, 8288, 2048, 50, 14, 1, false⟩]
private def m7hr1_04b_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨8288, 8303, 2048, 50, 14, 1, false⟩, ⟨8303, 8318, 2048, 50, 14, 1, false⟩,
   ⟨8318, 8333, 2048, 50, 14, 1, false⟩, ⟨8333, 8348, 2048, 50, 14, 1, false⟩,
   ⟨8348, 8363, 2048, 50, 14, 1, false⟩, ⟨8363, 8378, 2048, 50, 14, 1, false⟩,
   ⟨8378, 8393, 2048, 50, 14, 1, false⟩, ⟨8393, 8408, 2048, 50, 14, 1, false⟩,
   ⟨8408, 8423, 2048, 50, 14, 1, false⟩, ⟨8423, 8438, 2048, 50, 14, 1, false⟩,
   ⟨8438, 8453, 2048, 50, 14, 1, false⟩, ⟨8453, 8468, 2048, 50, 14, 1, false⟩,
   ⟨8468, 8483, 2048, 50, 14, 1, false⟩, ⟨8483, 8498, 2048, 50, 14, 1, false⟩,
   ⟨8498, 8513, 2048, 50, 14, 1, false⟩, ⟨8513, 8528, 2048, 50, 14, 1, false⟩,
   ⟨8528, 8543, 2048, 50, 14, 1, false⟩, ⟨8543, 8558, 2048, 50, 14, 1, false⟩,
   ⟨8558, 8573, 2048, 50, 14, 1, false⟩, ⟨8573, 8588, 2048, 50, 14, 1, false⟩,
   ⟨8588, 8603, 2048, 50, 15, 1, false⟩, ⟨8603, 8618, 2048, 50, 15, 1, false⟩,
   ⟨8618, 8633, 2048, 50, 15, 1, false⟩, ⟨8633, 8648, 2048, 50, 15, 1, false⟩,
   ⟨8648, 8663, 2048, 50, 15, 1, false⟩, ⟨8663, 8678, 2048, 50, 15, 1, false⟩,
   ⟨8678, 8693, 2048, 50, 15, 1, false⟩, ⟨8693, 8708, 2048, 50, 15, 1, false⟩,
   ⟨8708, 8723, 2048, 50, 15, 1, false⟩, ⟨8723, 8738, 2048, 50, 15, 1, false⟩,
   ⟨8738, 8753, 2048, 50, 15, 1, false⟩, ⟨8753, 8768, 2048, 50, 15, 1, false⟩,
   ⟨8768, 8783, 2048, 50, 15, 1, false⟩, ⟨8783, 8798, 2048, 50, 15, 1, false⟩,
   ⟨8798, 8813, 2048, 50, 15, 1, false⟩, ⟨8813, 8828, 2048, 50, 14, 1, false⟩,
   ⟨8828, 8843, 2048, 50, 14, 1, false⟩, ⟨8843, 8858, 2048, 50, 14, 1, false⟩,
   ⟨8858, 8873, 2048, 50, 14, 1, false⟩, ⟨8873, 8888, 2048, 50, 14, 1, false⟩,
   ⟨8888, 8903, 2048, 50, 14, 1, false⟩, ⟨8903, 8918, 2048, 50, 14, 1, false⟩,
   ⟨8918, 8933, 2048, 50, 14, 1, false⟩, ⟨8933, 8948, 2048, 50, 14, 1, false⟩,
   ⟨8948, 8963, 2048, 50, 14, 1, false⟩, ⟨8963, 8978, 2048, 50, 14, 1, false⟩,
   ⟨8978, 8993, 2048, 50, 13, 1, false⟩, ⟨8993, 9023, 2048, 44, 16, 1, false⟩,
   ⟨9023, 9053, 2048, 44, 15, 1, false⟩, ⟨9053, 9083, 2048, 44, 15, 1, false⟩,
   ⟨9083, 9113, 2048, 44, 14, 1, false⟩, ⟨9113, 9143, 2048, 44, 14, 1, false⟩,
   ⟨9143, 9173, 2048, 44, 14, 1, false⟩, ⟨9173, 9203, 2048, 44, 13, 1, false⟩,
   ⟨9203, 9233, 2048, 44, 13, 1, false⟩, ⟨18466, 18511, 4096, 44, 13, 1, false⟩,
   ⟨18511, 18556, 4096, 44, 13, 1, false⟩]
private def m7hr1_04b_od2_g0_boxes : List OddFastBox :=
  m7hr1_04b_od2_g0_boxes_c0 ++ m7hr1_04b_od2_g0_boxes_c1
private theorem m7hr1_04b_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_pPos m7hr1_04b_pNeg m7hr1_04b_pPosCol m7hr1_04b_pNegCol
      2057 2060 5469 5472 4000 2 48 1 18556 4096
      8288 2048 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_pPos m7hr1_04b_pNeg m7hr1_04b_pPosCol m7hr1_04b_pNegCol
      2057 2060 5469 5472 4000 2 48 1 18556 4096
      3679 1024 (m7hr1_04b_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_59 <|
  hr
private theorem m7hr1_04b_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_pPos m7hr1_04b_pNeg m7hr1_04b_pPosCol m7hr1_04b_pNegCol
      2057 2060 5469 5472 4000 2 48 1 18556 4096
      8288 2048 m7hr1_04b_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od2_g0_116 <|
  checkOddSegFast_nil (by decide)
private theorem m7hr1_04b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_pPos m7hr1_04b_pNeg m7hr1_04b_pPosCol m7hr1_04b_pNegCol
      2057 2060 5469 5472 4000 2 48 1 18556 4096
      3679 1024 m7hr1_04b_od2_g0_boxes = true :=
  m7hr1_04b_od2_g0_ok_s0 <|
  m7hr1_04b_od2_g0_ok_last

private theorem m7hr1_04b_od2_g0 :
    OnRect 2057 2060 5469 5472 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr1_04b_alpha 48 1 2
        3679 1024 18556 4096) :=
  m7hr1_04b_gOddSeg 2 3679 1024 (by decide) 18556 4096 (by decide)
    m7hr1_04b_od2_g0_boxes rfl m7hr1_04b_od2_g0_ok

private theorem m7hr1_04b_od3_g0_0 :
    m7hr1_04b_odBoxOk 3
      ⟨4545, 4560, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_1 :
    m7hr1_04b_odBoxOk 3
      ⟨4560, 4575, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_2 :
    m7hr1_04b_odBoxOk 3
      ⟨4575, 4590, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_3 :
    m7hr1_04b_odBoxOk 3
      ⟨4590, 4605, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_4 :
    m7hr1_04b_odBoxOk 3
      ⟨4605, 4620, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_5 :
    m7hr1_04b_odBoxOk 3
      ⟨9240, 9255, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_6 :
    m7hr1_04b_odBoxOk 3
      ⟨9255, 9270, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_7 :
    m7hr1_04b_odBoxOk 3
      ⟨9270, 9285, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_8 :
    m7hr1_04b_odBoxOk 3
      ⟨9285, 9300, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_9 :
    m7hr1_04b_odBoxOk 3
      ⟨9300, 9315, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_10 :
    m7hr1_04b_odBoxOk 3
      ⟨9315, 9330, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_11 :
    m7hr1_04b_odBoxOk 3
      ⟨9330, 9345, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_12 :
    m7hr1_04b_odBoxOk 3
      ⟨9345, 9360, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_13 :
    m7hr1_04b_odBoxOk 3
      ⟨9360, 9375, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_14 :
    m7hr1_04b_odBoxOk 3
      ⟨9375, 9390, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_15 :
    m7hr1_04b_odBoxOk 3
      ⟨9390, 9405, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_16 :
    m7hr1_04b_odBoxOk 3
      ⟨9405, 9420, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_17 :
    m7hr1_04b_odBoxOk 3
      ⟨9420, 9435, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_18 :
    m7hr1_04b_odBoxOk 3
      ⟨9435, 9450, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_19 :
    m7hr1_04b_odBoxOk 3
      ⟨9450, 9465, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_20 :
    m7hr1_04b_odBoxOk 3
      ⟨9465, 9480, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_21 :
    m7hr1_04b_odBoxOk 3
      ⟨9480, 9495, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_22 :
    m7hr1_04b_odBoxOk 3
      ⟨9495, 9510, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_23 :
    m7hr1_04b_odBoxOk 3
      ⟨9510, 9525, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_24 :
    m7hr1_04b_odBoxOk 3
      ⟨9525, 9540, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_25 :
    m7hr1_04b_odBoxOk 3
      ⟨9540, 9555, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_26 :
    m7hr1_04b_odBoxOk 3
      ⟨9555, 9570, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_27 :
    m7hr1_04b_odBoxOk 3
      ⟨9570, 9585, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_28 :
    m7hr1_04b_odBoxOk 3
      ⟨9585, 9600, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_29 :
    m7hr1_04b_odBoxOk 3
      ⟨9600, 9615, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_30 :
    m7hr1_04b_odBoxOk 3
      ⟨9615, 9630, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_31 :
    m7hr1_04b_odBoxOk 3
      ⟨9630, 9645, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_32 :
    m7hr1_04b_odBoxOk 3
      ⟨9645, 9660, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_33 :
    m7hr1_04b_odBoxOk 3
      ⟨9660, 9675, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_34 :
    m7hr1_04b_odBoxOk 3
      ⟨9675, 9690, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_35 :
    m7hr1_04b_odBoxOk 3
      ⟨9690, 9705, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_36 :
    m7hr1_04b_odBoxOk 3
      ⟨9705, 9720, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_37 :
    m7hr1_04b_odBoxOk 3
      ⟨9720, 9735, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_38 :
    m7hr1_04b_odBoxOk 3
      ⟨9735, 9750, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_39 :
    m7hr1_04b_odBoxOk 3
      ⟨9750, 9765, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_40 :
    m7hr1_04b_odBoxOk 3
      ⟨9765, 9795, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_41 :
    m7hr1_04b_odBoxOk 3
      ⟨9795, 9825, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_42 :
    m7hr1_04b_odBoxOk 3
      ⟨9825, 9855, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_43 :
    m7hr1_04b_odBoxOk 3
      ⟨9855, 9885, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_44 :
    m7hr1_04b_odBoxOk 3
      ⟨9885, 9915, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_45 :
    m7hr1_04b_odBoxOk 3
      ⟨9915, 9945, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_46 :
    m7hr1_04b_odBoxOk 3
      ⟨9945, 9975, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_47 :
    m7hr1_04b_odBoxOk 3
      ⟨9975, 10005, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_48 :
    m7hr1_04b_odBoxOk 3
      ⟨20010, 20055, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od3_g0_49 :
    m7hr1_04b_odBoxOk 3
      ⟨20055, 20100, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m7hr1_04b_od3_g0_boxes : List OddFastBox :=
  [⟨4545, 4560, 1024, 44, 14, 1, true⟩, ⟨4560, 4575, 1024, 44, 14, 1, true⟩,
   ⟨4575, 4590, 1024, 44, 14, 1, true⟩, ⟨4590, 4605, 1024, 44, 14, 1, true⟩,
   ⟨4605, 4620, 1024, 44, 15, 1, true⟩, ⟨9240, 9255, 2048, 50, 14, 1, false⟩,
   ⟨9255, 9270, 2048, 50, 14, 1, false⟩, ⟨9270, 9285, 2048, 50, 14, 1, false⟩,
   ⟨9285, 9300, 2048, 50, 14, 1, false⟩, ⟨9300, 9315, 2048, 50, 14, 1, false⟩,
   ⟨9315, 9330, 2048, 50, 14, 1, false⟩, ⟨9330, 9345, 2048, 50, 14, 1, false⟩,
   ⟨9345, 9360, 2048, 50, 14, 1, false⟩, ⟨9360, 9375, 2048, 50, 14, 1, false⟩,
   ⟨9375, 9390, 2048, 50, 14, 1, false⟩, ⟨9390, 9405, 2048, 50, 14, 1, false⟩,
   ⟨9405, 9420, 2048, 50, 14, 1, false⟩, ⟨9420, 9435, 2048, 50, 14, 1, false⟩,
   ⟨9435, 9450, 2048, 50, 14, 1, false⟩, ⟨9450, 9465, 2048, 50, 14, 1, false⟩,
   ⟨9465, 9480, 2048, 50, 14, 1, false⟩, ⟨9480, 9495, 2048, 50, 14, 1, false⟩,
   ⟨9495, 9510, 2048, 50, 14, 1, false⟩, ⟨9510, 9525, 2048, 50, 14, 1, false⟩,
   ⟨9525, 9540, 2048, 50, 14, 1, false⟩, ⟨9540, 9555, 2048, 50, 14, 1, false⟩,
   ⟨9555, 9570, 2048, 50, 14, 1, false⟩, ⟨9570, 9585, 2048, 50, 14, 1, false⟩,
   ⟨9585, 9600, 2048, 50, 14, 1, false⟩, ⟨9600, 9615, 2048, 50, 14, 1, false⟩,
   ⟨9615, 9630, 2048, 50, 14, 1, false⟩, ⟨9630, 9645, 2048, 50, 14, 1, false⟩,
   ⟨9645, 9660, 2048, 50, 14, 1, false⟩, ⟨9660, 9675, 2048, 50, 14, 1, false⟩,
   ⟨9675, 9690, 2048, 50, 14, 1, false⟩, ⟨9690, 9705, 2048, 50, 14, 1, false⟩,
   ⟨9705, 9720, 2048, 50, 13, 1, false⟩, ⟨9720, 9735, 2048, 50, 13, 1, false⟩,
   ⟨9735, 9750, 2048, 50, 13, 1, false⟩, ⟨9750, 9765, 2048, 50, 13, 1, false⟩,
   ⟨9765, 9795, 2048, 44, 16, 1, false⟩, ⟨9795, 9825, 2048, 44, 15, 1, false⟩,
   ⟨9825, 9855, 2048, 44, 15, 1, false⟩, ⟨9855, 9885, 2048, 44, 14, 1, false⟩,
   ⟨9885, 9915, 2048, 44, 14, 1, false⟩, ⟨9915, 9945, 2048, 44, 14, 1, false⟩,
   ⟨9945, 9975, 2048, 44, 14, 1, false⟩, ⟨9975, 10005, 2048, 44, 14, 1, false⟩,
   ⟨20010, 20055, 4096, 44, 13, 1, false⟩, ⟨20055, 20100, 4096, 44, 13, 1, false⟩]
private theorem m7hr1_04b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_pPos m7hr1_04b_pNeg m7hr1_04b_pPosCol m7hr1_04b_pNegCol
      2057 2060 5469 5472 4000 3 48 1 20100 4096 4545 1024 m7hr1_04b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od3_g0_49 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr1_04b_od3_g0 :
    OnRect 2057 2060 5469 5472 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr1_04b_alpha 48 1 3
        4545 1024 20100 4096) :=
  m7hr1_04b_gOddSeg 3 4545 1024 (by decide) 20100 4096 (by decide)
    m7hr1_04b_od3_g0_boxes rfl m7hr1_04b_od3_g0_ok

private theorem m7hr1_04b_od4_g0_0 :
    m7hr1_04b_odBoxOk 4
      ⟨6233, 6249, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od4_g0_1 :
    m7hr1_04b_odBoxOk 4
      ⟨6249, 6265, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m7hr1_04b_od4_g0_boxes : List OddFastBox :=
  [⟨6233, 6249, 1024, 42, 13, 1, false⟩, ⟨6249, 6265, 1024, 42, 13, 1, false⟩]
private theorem m7hr1_04b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_pPos m7hr1_04b_pNeg m7hr1_04b_pPosCol m7hr1_04b_pNegCol
      2057 2060 5469 5472 4000 4 48 1 6265 1024 6233 1024 m7hr1_04b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od4_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr1_04b_od4_g0 :
    OnRect 2057 2060 5469 5472 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr1_04b_alpha 48 1 4
        6233 1024 6265 1024) :=
  m7hr1_04b_gOddSeg 4 6233 1024 (by decide) 6265 1024 (by decide)
    m7hr1_04b_od4_g0_boxes rfl m7hr1_04b_od4_g0_ok

private theorem m7hr1_04b_od5_g0_0 :
    m7hr1_04b_odBoxOk 5
      ⟨7085, 7097, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od5_g0_1 :
    m7hr1_04b_odBoxOk 5
      ⟨7097, 7109, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od5_g0_2 :
    m7hr1_04b_odBoxOk 5
      ⟨7109, 7121, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od5_g0_3 :
    m7hr1_04b_odBoxOk 5
      ⟨7121, 7133, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od5_g0_4 :
    m7hr1_04b_odBoxOk 5
      ⟨7133, 7145, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od5_g0_5 :
    m7hr1_04b_odBoxOk 5
      ⟨7145, 7157, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od5_g0_6 :
    m7hr1_04b_odBoxOk 5
      ⟨7157, 7169, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od5_g0_7 :
    m7hr1_04b_odBoxOk 5
      ⟨7169, 7181, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m7hr1_04b_od5_g0_boxes : List OddFastBox :=
  [⟨7085, 7097, 1024, 42, 12, 1, false⟩, ⟨7097, 7109, 1024, 42, 12, 1, false⟩,
   ⟨7109, 7121, 1024, 42, 12, 1, false⟩, ⟨7121, 7133, 1024, 42, 12, 1, false⟩,
   ⟨7133, 7145, 1024, 42, 12, 1, false⟩, ⟨7145, 7157, 1024, 42, 12, 1, false⟩,
   ⟨7157, 7169, 1024, 42, 12, 1, false⟩, ⟨7169, 7181, 1024, 41, 12, 1, false⟩]
private theorem m7hr1_04b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_pPos m7hr1_04b_pNeg m7hr1_04b_pPosCol m7hr1_04b_pNegCol
      2057 2060 5469 5472 4000 5 48 1 7181 1024 7085 1024 m7hr1_04b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7hr1_04b_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m7hr1_04b_od5_g0 :
    OnRect 2057 2060 5469 5472 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7hr1_04b_alpha 48 1 5
        7085 1024 7181 1024) :=
  m7hr1_04b_gOddSeg 5 7085 1024 (by decide) 7181 1024 (by decide)
    m7hr1_04b_od5_g0_boxes rfl m7hr1_04b_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
