/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A24ababCore

/-!
# Tile-level gap boxes for `m7a_24abab` (windows the parent `pcp005` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_24abab_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_24abab_m11 m7a_24abab_m12 m7a_24abab_m22
      m7a_24abab_m11Col m7a_24abab_m12Col m7a_24abab_m22Col
      m7a_24abab_hsI m7a_24abab_hσI m7a_24abab_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4117 4120 9840 9850 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_24abab_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_24abab_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_24abab_m11 m7a_24abab_m12 m7a_24abab_m22
    m7a_24abab_m11Col m7a_24abab_m12Col m7a_24abab_m22Col
    (by decide) (by decide) (by decide) m7a_24abab_mat_ok
    m7a_24abab_m11Col_ok m7a_24abab_m12Col_ok m7a_24abab_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_24abab_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_24abab_pPos m7a_24abab_pNeg
      m7a_24abab_pPosCol m7a_24abab_pNegCol
      4117 4120 9840 9850 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4117 4120 9840 9850 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_24abab_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_24abab_δ0I.Mem s35_scale
      (((9840 + 9850 - (4117 + 4120) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_24abab_hδI.Mem s35_scale
      (((9850 - 9840 + (4120 - 4117) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_24abab_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_24abab_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_24abab_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_24abab_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_24abab_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_24abab_psi_ok
    m7a_24abab_pPosCol_ok m7a_24abab_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_24abab_od0_g0_0 :
    m7a_24abab_odBoxOk 0
      ⟨192, 193, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private def m7a_24abab_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 9, 1, false⟩]
private theorem m7a_24abab_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_24abab_pPos m7a_24abab_pNeg m7a_24abab_pPosCol m7a_24abab_pNegCol
      4117 4120 9840 9850 8000 0 48 1 193 64 192 64 m7a_24abab_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_24abab_od0_g0 :
    OnRect 4117 4120 9840 9850 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_24abab_alpha 48 1 0
        192 64 193 64) :=
  m7a_24abab_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    m7a_24abab_od0_g0_boxes rfl m7a_24abab_od0_g0_ok

private theorem m7a_24abab_od1_g0_0 :
    m7a_24abab_odBoxOk 1
      ⟨64, 65, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private def m7a_24abab_od1_g0_boxes : List OddFastBox :=
  [⟨64, 65, 32, 46, 13, 1, true⟩]
private theorem m7a_24abab_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_24abab_pPos m7a_24abab_pNeg m7a_24abab_pPosCol m7a_24abab_pNegCol
      4117 4120 9840 9850 8000 1 48 1 65 32 64 32 m7a_24abab_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_24abab_od1_g0 :
    OnRect 4117 4120 9840 9850 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_24abab_alpha 48 1 1
        64 32 65 32) :=
  m7a_24abab_gOddSeg 1 64 32 (by decide) 65 32 (by decide)
    m7a_24abab_od1_g0_boxes rfl m7a_24abab_od1_g0_ok

private theorem m7a_24abab_od2_g0_0 :
    m7a_24abab_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_1 :
    m7a_24abab_odBoxOk 2
      ⟨105, 106, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_2 :
    m7a_24abab_odBoxOk 2
      ⟨106, 107, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_3 :
    m7a_24abab_odBoxOk 2
      ⟨107, 108, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_4 :
    m7a_24abab_odBoxOk 2
      ⟨216, 217, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_5 :
    m7a_24abab_odBoxOk 2
      ⟨217, 218, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_6 :
    m7a_24abab_odBoxOk 2
      ⟨218, 219, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_7 :
    m7a_24abab_odBoxOk 2
      ⟨438, 439, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_8 :
    m7a_24abab_odBoxOk 2
      ⟨439, 440, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_9 :
    m7a_24abab_odBoxOk 2
      ⟨440, 441, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_10 :
    m7a_24abab_odBoxOk 2
      ⟨882, 883, 256, 51, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_11 :
    m7a_24abab_odBoxOk 2
      ⟨883, 884, 256, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_12 :
    m7a_24abab_odBoxOk 2
      ⟨884, 885, 256, 51, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_13 :
    m7a_24abab_odBoxOk 2
      ⟨885, 886, 256, 51, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_14 :
    m7a_24abab_odBoxOk 2
      ⟨886, 887, 256, 51, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_15 :
    m7a_24abab_odBoxOk 2
      ⟨887, 888, 256, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_16 :
    m7a_24abab_odBoxOk 2
      ⟨444, 445, 128, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_17 :
    m7a_24abab_odBoxOk 2
      ⟨445, 446, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_18 :
    m7a_24abab_odBoxOk 2
      ⟨446, 447, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_19 :
    m7a_24abab_odBoxOk 2
      ⟨447, 449, 128, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_20 :
    m7a_24abab_odBoxOk 2
      ⟨449, 450, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_21 :
    m7a_24abab_odBoxOk 2
      ⟨450, 451, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_22 :
    m7a_24abab_odBoxOk 2
      ⟨451, 452, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_23 :
    m7a_24abab_odBoxOk 2
      ⟨226, 227, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_24 :
    m7a_24abab_odBoxOk 2
      ⟨227, 228, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_25 :
    m7a_24abab_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_26 :
    m7a_24abab_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_27 :
    m7a_24abab_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_28 :
    m7a_24abab_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_29 :
    m7a_24abab_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_30 :
    m7a_24abab_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_31 :
    m7a_24abab_odBoxOk 2
      ⟨117, 118, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_32 :
    m7a_24abab_odBoxOk 2
      ⟨118, 119, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_33 :
    m7a_24abab_odBoxOk 2
      ⟨119, 120, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_34 :
    m7a_24abab_odBoxOk 2
      ⟨120, 121, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_35 :
    m7a_24abab_odBoxOk 2
      ⟨121, 122, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_36 :
    m7a_24abab_odBoxOk 2
      ⟨122, 123, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_37 :
    m7a_24abab_odBoxOk 2
      ⟨123, 124, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_38 :
    m7a_24abab_odBoxOk 2
      ⟨124, 125, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_39 :
    m7a_24abab_odBoxOk 2
      ⟨125, 126, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_40 :
    m7a_24abab_odBoxOk 2
      ⟨126, 127, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_41 :
    m7a_24abab_odBoxOk 2
      ⟨127, 128, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_42 :
    m7a_24abab_odBoxOk 2
      ⟨128, 129, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_43 :
    m7a_24abab_odBoxOk 2
      ⟨129, 130, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_44 :
    m7a_24abab_odBoxOk 2
      ⟨130, 131, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_45 :
    m7a_24abab_odBoxOk 2
      ⟨131, 132, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_46 :
    m7a_24abab_odBoxOk 2
      ⟨132, 133, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_47 :
    m7a_24abab_odBoxOk 2
      ⟨133, 134, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_48 :
    m7a_24abab_odBoxOk 2
      ⟨134, 135, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_49 :
    m7a_24abab_odBoxOk 2
      ⟨135, 136, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_50 :
    m7a_24abab_odBoxOk 2
      ⟨136, 137, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_51 :
    m7a_24abab_odBoxOk 2
      ⟨137, 138, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_52 :
    m7a_24abab_odBoxOk 2
      ⟨138, 139, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_53 :
    m7a_24abab_odBoxOk 2
      ⟨139, 140, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_54 :
    m7a_24abab_odBoxOk 2
      ⟨140, 141, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_55 :
    m7a_24abab_odBoxOk 2
      ⟨141, 142, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_56 :
    m7a_24abab_odBoxOk 2
      ⟨142, 143, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_57 :
    m7a_24abab_odBoxOk 2
      ⟨143, 144, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_58 :
    m7a_24abab_odBoxOk 2
      ⟨144, 145, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_59 :
    m7a_24abab_odBoxOk 2
      ⟨145, 146, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_60 :
    m7a_24abab_odBoxOk 2
      ⟨146, 147, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_61 :
    m7a_24abab_odBoxOk 2
      ⟨147, 148, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_62 :
    m7a_24abab_odBoxOk 2
      ⟨74, 75, 16, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od2_g0_63 :
    m7a_24abab_odBoxOk 2
      ⟨300, 301, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private def m7a_24abab_od2_g0_boxes : List OddFastBox :=
  [⟨104, 105, 32, 45, 12, 1, true⟩, ⟨105, 106, 32, 45, 13, 1, true⟩,
   ⟨106, 107, 32, 45, 13, 1, true⟩, ⟨107, 108, 32, 45, 15, 1, true⟩,
   ⟨216, 217, 64, 45, 13, 1, true⟩, ⟨217, 218, 64, 45, 14, 1, true⟩,
   ⟨218, 219, 64, 45, 15, 1, true⟩, ⟨438, 439, 128, 45, 15, 1, true⟩,
   ⟨439, 440, 128, 45, 15, 1, true⟩, ⟨440, 441, 128, 45, 15, 4, true⟩,
   ⟨882, 883, 256, 51, 15, 4, true⟩, ⟨883, 884, 256, 51, 16, 4, true⟩,
   ⟨884, 885, 256, 51, 17, 4, true⟩, ⟨885, 886, 256, 51, 17, 4, true⟩,
   ⟨886, 887, 256, 51, 17, 4, true⟩, ⟨887, 888, 256, 51, 16, 4, true⟩,
   ⟨444, 445, 128, 45, 17, 4, true⟩, ⟨445, 446, 128, 45, 16, 1, true⟩,
   ⟨446, 447, 128, 45, 15, 1, true⟩, ⟨447, 449, 128, 45, 17, 1, true⟩,
   ⟨449, 450, 128, 45, 14, 1, false⟩, ⟨450, 451, 128, 45, 13, 1, false⟩,
   ⟨451, 452, 128, 45, 13, 1, false⟩, ⟨226, 227, 64, 45, 15, 1, false⟩,
   ⟨227, 228, 64, 45, 14, 1, false⟩, ⟨228, 229, 64, 45, 13, 1, false⟩,
   ⟨229, 230, 64, 45, 13, 1, false⟩, ⟨230, 231, 64, 45, 12, 1, false⟩,
   ⟨231, 232, 64, 45, 12, 1, false⟩, ⟨232, 233, 64, 45, 12, 1, false⟩,
   ⟨233, 234, 64, 45, 12, 1, false⟩, ⟨117, 118, 32, 45, 14, 1, false⟩,
   ⟨118, 119, 32, 45, 13, 1, false⟩, ⟨119, 120, 32, 45, 12, 1, false⟩,
   ⟨120, 121, 32, 45, 12, 1, false⟩, ⟨121, 122, 32, 45, 12, 1, false⟩,
   ⟨122, 123, 32, 45, 11, 1, false⟩, ⟨123, 124, 32, 45, 11, 1, false⟩,
   ⟨124, 125, 32, 45, 11, 1, false⟩, ⟨125, 126, 32, 45, 11, 1, false⟩,
   ⟨126, 127, 32, 45, 11, 1, false⟩, ⟨127, 128, 32, 45, 11, 1, false⟩,
   ⟨128, 129, 32, 44, 11, 1, false⟩, ⟨129, 130, 32, 44, 11, 1, false⟩,
   ⟨130, 131, 32, 44, 11, 1, false⟩, ⟨131, 132, 32, 44, 11, 1, false⟩,
   ⟨132, 133, 32, 44, 11, 1, false⟩, ⟨133, 134, 32, 44, 11, 1, false⟩,
   ⟨134, 135, 32, 44, 11, 1, false⟩, ⟨135, 136, 32, 44, 11, 1, false⟩,
   ⟨136, 137, 32, 44, 11, 1, false⟩, ⟨137, 138, 32, 44, 11, 1, false⟩,
   ⟨138, 139, 32, 44, 11, 1, false⟩, ⟨139, 140, 32, 44, 11, 1, false⟩,
   ⟨140, 141, 32, 44, 11, 1, false⟩, ⟨141, 142, 32, 44, 11, 1, false⟩,
   ⟨142, 143, 32, 44, 11, 1, false⟩, ⟨143, 144, 32, 44, 11, 1, false⟩,
   ⟨144, 145, 32, 44, 11, 1, false⟩, ⟨145, 146, 32, 44, 11, 1, false⟩,
   ⟨146, 147, 32, 44, 11, 1, false⟩, ⟨147, 148, 32, 44, 11, 1, false⟩,
   ⟨74, 75, 16, 44, 13, 1, false⟩, ⟨300, 301, 64, 44, 9, 1, false⟩]
private theorem m7a_24abab_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_24abab_pPos m7a_24abab_pNeg m7a_24abab_pPosCol m7a_24abab_pNegCol
      4117 4120 9840 9850 8000 2 48 1 301 64 104 32 m7a_24abab_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od2_g0_63 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_24abab_od2_g0 :
    OnRect 4117 4120 9840 9850 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_24abab_alpha 48 1 2
        104 32 301 64) :=
  m7a_24abab_gOddSeg 2 104 32 (by decide) 301 64 (by decide)
    m7a_24abab_od2_g0_boxes rfl m7a_24abab_od2_g0_ok

private theorem m7a_24abab_od3_g0_0 :
    m7a_24abab_odBoxOk 3
      ⟨1077, 1085, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_1 :
    m7a_24abab_odBoxOk 3
      ⟨1085, 1093, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_2 :
    m7a_24abab_odBoxOk 3
      ⟨1093, 1101, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_3 :
    m7a_24abab_odBoxOk 3
      ⟨1101, 1109, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_4 :
    m7a_24abab_odBoxOk 3
      ⟨1109, 1117, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_5 :
    m7a_24abab_odBoxOk 3
      ⟨1117, 1125, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_6 :
    m7a_24abab_odBoxOk 3
      ⟨1125, 1133, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_7 :
    m7a_24abab_odBoxOk 3
      ⟨1133, 1141, 256, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_8 :
    m7a_24abab_odBoxOk 3
      ⟨1141, 1145, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_9 :
    m7a_24abab_odBoxOk 3
      ⟨1145, 1149, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_10 :
    m7a_24abab_odBoxOk 3
      ⟨1149, 1153, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_11 :
    m7a_24abab_odBoxOk 3
      ⟨1153, 1157, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_12 :
    m7a_24abab_odBoxOk 3
      ⟨1157, 1161, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_13 :
    m7a_24abab_odBoxOk 3
      ⟨1161, 1165, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_14 :
    m7a_24abab_odBoxOk 3
      ⟨1165, 1169, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_15 :
    m7a_24abab_odBoxOk 3
      ⟨1169, 1173, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_16 :
    m7a_24abab_odBoxOk 3
      ⟨1173, 1177, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_17 :
    m7a_24abab_odBoxOk 3
      ⟨1177, 1181, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_18 :
    m7a_24abab_odBoxOk 3
      ⟨1181, 1185, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_19 :
    m7a_24abab_odBoxOk 3
      ⟨1185, 1189, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_20 :
    m7a_24abab_odBoxOk 3
      ⟨1189, 1193, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_21 :
    m7a_24abab_odBoxOk 3
      ⟨1193, 1197, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_22 :
    m7a_24abab_odBoxOk 3
      ⟨1197, 1201, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_23 :
    m7a_24abab_odBoxOk 3
      ⟨1201, 1205, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_24 :
    m7a_24abab_odBoxOk 3
      ⟨1205, 1213, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_25 :
    m7a_24abab_odBoxOk 3
      ⟨1213, 1221, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_26 :
    m7a_24abab_odBoxOk 3
      ⟨1221, 1229, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_27 :
    m7a_24abab_odBoxOk 3
      ⟨1229, 1237, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_28 :
    m7a_24abab_odBoxOk 3
      ⟨1237, 1245, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_29 :
    m7a_24abab_odBoxOk 3
      ⟨1245, 1253, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_30 :
    m7a_24abab_odBoxOk 3
      ⟨1253, 1261, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_24abab_od3_g0_31 :
    m7a_24abab_odBoxOk 3
      ⟨1261, 1273, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m7a_24abab_od3_g0_boxes : List OddFastBox :=
  [⟨1077, 1085, 256, 44, 12, 1, true⟩, ⟨1085, 1093, 256, 44, 12, 1, true⟩,
   ⟨1093, 1101, 256, 44, 12, 1, true⟩, ⟨1101, 1109, 256, 44, 12, 1, true⟩,
   ⟨1109, 1117, 256, 44, 13, 1, true⟩, ⟨1117, 1125, 256, 44, 13, 1, true⟩,
   ⟨1125, 1133, 256, 44, 14, 1, true⟩, ⟨1133, 1141, 256, 44, 15, 1, true⟩,
   ⟨1141, 1145, 256, 44, 12, 1, true⟩, ⟨1145, 1149, 256, 44, 13, 1, true⟩,
   ⟨1149, 1153, 256, 44, 13, 1, true⟩, ⟨1153, 1157, 256, 44, 14, 1, false⟩,
   ⟨1157, 1161, 256, 44, 14, 1, false⟩, ⟨1161, 1165, 256, 44, 13, 1, false⟩,
   ⟨1165, 1169, 256, 44, 13, 1, false⟩, ⟨1169, 1173, 256, 44, 13, 1, false⟩,
   ⟨1173, 1177, 256, 44, 13, 1, false⟩, ⟨1177, 1181, 256, 44, 13, 1, false⟩,
   ⟨1181, 1185, 256, 44, 12, 1, false⟩, ⟨1185, 1189, 256, 44, 12, 1, false⟩,
   ⟨1189, 1193, 256, 44, 12, 1, false⟩, ⟨1193, 1197, 256, 44, 12, 1, false⟩,
   ⟨1197, 1201, 256, 44, 12, 1, false⟩, ⟨1201, 1205, 256, 44, 12, 1, false⟩,
   ⟨1205, 1213, 256, 44, 14, 1, false⟩, ⟨1213, 1221, 256, 44, 12, 1, false⟩,
   ⟨1221, 1229, 256, 44, 12, 1, false⟩, ⟨1229, 1237, 256, 44, 12, 1, false⟩,
   ⟨1237, 1245, 256, 44, 11, 1, false⟩, ⟨1245, 1253, 256, 44, 11, 1, false⟩,
   ⟨1253, 1261, 256, 44, 11, 1, false⟩, ⟨1261, 1273, 256, 44, 12, 1, false⟩]
private theorem m7a_24abab_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_24abab_pPos m7a_24abab_pNeg m7a_24abab_pPosCol m7a_24abab_pNegCol
      4117 4120 9840 9850 8000 3 48 1 1273 256 1077 256 m7a_24abab_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_24abab_od3_g0_31 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_24abab_od3_g0 :
    OnRect 4117 4120 9840 9850 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_24abab_alpha 48 1 3
        1077 256 1273 256) :=
  m7a_24abab_gOddSeg 3 1077 256 (by decide) 1273 256 (by decide)
    m7a_24abab_od3_g0_boxes rfl m7a_24abab_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
