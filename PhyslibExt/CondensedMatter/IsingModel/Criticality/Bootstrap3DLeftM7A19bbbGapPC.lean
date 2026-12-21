/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A19bbbCore

/-!
# Tile-level gap boxes for `m7a_19bbb` (windows the parent `pcp063` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_19bbb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_19bbb_m11 m7a_19bbb_m12 m7a_19bbb_m22
      m7a_19bbb_m11Col m7a_19bbb_m12Col m7a_19bbb_m22Col
      m7a_19bbb_hsI m7a_19bbb_hσI m7a_19bbb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 4835 4840 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_19bbb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_19bbb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_19bbb_m11 m7a_19bbb_m12 m7a_19bbb_m22
    m7a_19bbb_m11Col m7a_19bbb_m12Col m7a_19bbb_m22Col
    (by decide) (by decide) (by decide) m7a_19bbb_mat_ok
    m7a_19bbb_m11Col_ok m7a_19bbb_m12Col_ok m7a_19bbb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_19bbb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_19bbb_pPos m7a_19bbb_pNeg
      m7a_19bbb_pPosCol m7a_19bbb_pNegCol
      2057 2060 4835 4840 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 4835 4840 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_19bbb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_19bbb_δ0I.Mem s35_scale
      (((4835 + 4840 - (2057 + 2060) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_19bbb_hδI.Mem s35_scale
      (((4840 - 4835 + (2060 - 2057) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_19bbb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_19bbb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_19bbb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_19bbb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_19bbb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_19bbb_psi_ok
    m7a_19bbb_pPosCol_ok m7a_19bbb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_19bbb_ev4_g0_0 :
    m7a_19bbb_evBoxOk 4
      ⟨320, 321, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private def m7a_19bbb_ev4_g0_boxes : List EvenFastBox :=
  [⟨320, 321, 64, 22, 7, 1⟩]
private theorem m7a_19bbb_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7a_19bbb_m11 m7a_19bbb_m12 m7a_19bbb_m22
      m7a_19bbb_m11Col m7a_19bbb_m12Col m7a_19bbb_m22Col
      m7a_19bbb_hsI m7a_19bbb_hσI m7a_19bbb_heI
      4 48 1 321 64 320 64 m7a_19bbb_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7a_19bbb_ev4_g0_0 <|
  checkEvenSegFast_nil (by decide)

private theorem m7a_19bbb_ev4_g0 :
    OnRect 2057 2060 4835 4840 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_19bbb_alpha 48 1 4
        320 64 321 64) :=
  m7a_19bbb_gEvenSeg 4 320 64 (by decide) 321 64 (by decide)
    m7a_19bbb_ev4_g0_boxes rfl m7a_19bbb_ev4_g0_ok

private theorem m7a_19bbb_od2_g0_0 :
    m7a_19bbb_odBoxOk 2
      ⟨1663, 1679, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_1 :
    m7a_19bbb_odBoxOk 2
      ⟨1679, 1695, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_2 :
    m7a_19bbb_odBoxOk 2
      ⟨1695, 1711, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_3 :
    m7a_19bbb_odBoxOk 2
      ⟨1711, 1727, 512, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_4 :
    m7a_19bbb_odBoxOk 2
      ⟨1727, 1735, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_5 :
    m7a_19bbb_odBoxOk 2
      ⟨1735, 1743, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_6 :
    m7a_19bbb_odBoxOk 2
      ⟨1743, 1751, 512, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_7 :
    m7a_19bbb_odBoxOk 2
      ⟨1751, 1755, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_8 :
    m7a_19bbb_odBoxOk 2
      ⟨1755, 1759, 512, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_9 :
    m7a_19bbb_odBoxOk 2
      ⟨1759, 1763, 512, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_10 :
    m7a_19bbb_odBoxOk 2
      ⟨1763, 1765, 512, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_11 :
    m7a_19bbb_odBoxOk 2
      ⟨1765, 1767, 512, 51, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_12 :
    m7a_19bbb_odBoxOk 2
      ⟨1767, 1768, 512, 51, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_13 :
    m7a_19bbb_odBoxOk 2
      ⟨1768, 1769, 512, 51, 19, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_14 :
    m7a_19bbb_odBoxOk 2
      ⟨1769, 1770, 512, 51, 17, 5, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_15 :
    m7a_19bbb_odBoxOk 2
      ⟨885, 886, 256, 51, 20, 5, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_16 :
    m7a_19bbb_odBoxOk 2
      ⟨886, 887, 256, 51, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_17 :
    m7a_19bbb_odBoxOk 2
      ⟨887, 888, 256, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_18 :
    m7a_19bbb_odBoxOk 2
      ⟨444, 445, 128, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_19 :
    m7a_19bbb_odBoxOk 2
      ⟨445, 446, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_20 :
    m7a_19bbb_odBoxOk 2
      ⟨223, 224, 64, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_21 :
    m7a_19bbb_odBoxOk 2
      ⟨448, 449, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_22 :
    m7a_19bbb_odBoxOk 2
      ⟨449, 450, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_23 :
    m7a_19bbb_odBoxOk 2
      ⟨450, 451, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_24 :
    m7a_19bbb_odBoxOk 2
      ⟨451, 452, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_25 :
    m7a_19bbb_odBoxOk 2
      ⟨226, 227, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_26 :
    m7a_19bbb_odBoxOk 2
      ⟨227, 228, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_27 :
    m7a_19bbb_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_28 :
    m7a_19bbb_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_29 :
    m7a_19bbb_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_30 :
    m7a_19bbb_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_31 :
    m7a_19bbb_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_32 :
    m7a_19bbb_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_33 :
    m7a_19bbb_odBoxOk 2
      ⟨117, 118, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_34 :
    m7a_19bbb_odBoxOk 2
      ⟨118, 119, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_35 :
    m7a_19bbb_odBoxOk 2
      ⟨119, 120, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_36 :
    m7a_19bbb_odBoxOk 2
      ⟨120, 121, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_37 :
    m7a_19bbb_odBoxOk 2
      ⟨121, 122, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_38 :
    m7a_19bbb_odBoxOk 2
      ⟨122, 123, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_39 :
    m7a_19bbb_odBoxOk 2
      ⟨123, 124, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_40 :
    m7a_19bbb_odBoxOk 2
      ⟨124, 125, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_41 :
    m7a_19bbb_odBoxOk 2
      ⟨125, 126, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_42 :
    m7a_19bbb_odBoxOk 2
      ⟨126, 127, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_43 :
    m7a_19bbb_odBoxOk 2
      ⟨127, 128, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_44 :
    m7a_19bbb_odBoxOk 2
      ⟨128, 129, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_45 :
    m7a_19bbb_odBoxOk 2
      ⟨129, 130, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_46 :
    m7a_19bbb_odBoxOk 2
      ⟨130, 131, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_47 :
    m7a_19bbb_odBoxOk 2
      ⟨131, 132, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_48 :
    m7a_19bbb_odBoxOk 2
      ⟨132, 133, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_49 :
    m7a_19bbb_odBoxOk 2
      ⟨133, 134, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_50 :
    m7a_19bbb_odBoxOk 2
      ⟨134, 135, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_51 :
    m7a_19bbb_odBoxOk 2
      ⟨135, 136, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_52 :
    m7a_19bbb_odBoxOk 2
      ⟨136, 137, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_53 :
    m7a_19bbb_odBoxOk 2
      ⟨137, 138, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_54 :
    m7a_19bbb_odBoxOk 2
      ⟨138, 139, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_55 :
    m7a_19bbb_odBoxOk 2
      ⟨139, 140, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_56 :
    m7a_19bbb_odBoxOk 2
      ⟨140, 141, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_57 :
    m7a_19bbb_odBoxOk 2
      ⟨141, 142, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_58 :
    m7a_19bbb_odBoxOk 2
      ⟨142, 143, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_59 :
    m7a_19bbb_odBoxOk 2
      ⟨143, 144, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od2_g0_60 :
    m7a_19bbb_odBoxOk 2
      ⟨2304, 2327, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_19bbb_od2_g0_boxes : List OddFastBox :=
  [⟨1663, 1679, 512, 45, 12, 1, true⟩, ⟨1679, 1695, 512, 45, 13, 1, true⟩,
   ⟨1695, 1711, 512, 45, 13, 1, true⟩, ⟨1711, 1727, 512, 45, 16, 1, true⟩,
   ⟨1727, 1735, 512, 45, 13, 1, true⟩, ⟨1735, 1743, 512, 45, 14, 1, true⟩,
   ⟨1743, 1751, 512, 45, 16, 1, true⟩, ⟨1751, 1755, 512, 45, 15, 1, true⟩,
   ⟨1755, 1759, 512, 45, 16, 1, true⟩, ⟨1759, 1763, 512, 45, 16, 4, true⟩,
   ⟨1763, 1765, 512, 51, 16, 4, true⟩, ⟨1765, 1767, 512, 51, 17, 4, true⟩,
   ⟨1767, 1768, 512, 51, 17, 4, true⟩, ⟨1768, 1769, 512, 51, 19, 4, true⟩,
   ⟨1769, 1770, 512, 51, 17, 5, true⟩, ⟨885, 886, 256, 51, 20, 5, true⟩,
   ⟨886, 887, 256, 51, 17, 4, true⟩, ⟨887, 888, 256, 51, 16, 4, true⟩,
   ⟨444, 445, 128, 45, 16, 4, true⟩, ⟨445, 446, 128, 45, 16, 1, true⟩,
   ⟨223, 224, 64, 45, 17, 4, true⟩, ⟨448, 449, 128, 45, 14, 1, false⟩,
   ⟨449, 450, 128, 45, 14, 1, false⟩, ⟨450, 451, 128, 45, 13, 1, false⟩,
   ⟨451, 452, 128, 45, 13, 1, false⟩, ⟨226, 227, 64, 45, 15, 1, false⟩,
   ⟨227, 228, 64, 45, 13, 1, false⟩, ⟨228, 229, 64, 45, 13, 1, false⟩,
   ⟨229, 230, 64, 45, 13, 1, false⟩, ⟨230, 231, 64, 45, 12, 1, false⟩,
   ⟨231, 232, 64, 45, 12, 1, false⟩, ⟨232, 233, 64, 45, 12, 1, false⟩,
   ⟨233, 234, 64, 45, 12, 1, false⟩, ⟨117, 118, 32, 45, 13, 1, false⟩,
   ⟨118, 119, 32, 45, 13, 1, false⟩, ⟨119, 120, 32, 45, 12, 1, false⟩,
   ⟨120, 121, 32, 45, 12, 1, false⟩, ⟨121, 122, 32, 45, 11, 1, false⟩,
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
   ⟨142, 143, 32, 44, 11, 1, false⟩, ⟨143, 144, 32, 44, 10, 1, false⟩,
   ⟨2304, 2327, 512, 44, 11, 1, false⟩]
private theorem m7a_19bbb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_19bbb_pPos m7a_19bbb_pNeg m7a_19bbb_pPosCol m7a_19bbb_pNegCol
      2057 2060 4835 4840 4000 2 48 1 2327 512 1663 512 m7a_19bbb_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od2_g0_60 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_19bbb_od2_g0 :
    OnRect 2057 2060 4835 4840 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_19bbb_alpha 48 1 2
        1663 512 2327 512) :=
  m7a_19bbb_gOddSeg 2 1663 512 (by decide) 2327 512 (by decide)
    m7a_19bbb_od2_g0_boxes rfl m7a_19bbb_od2_g0_ok

private theorem m7a_19bbb_od3_g0_0 :
    m7a_19bbb_odBoxOk 3
      ⟨1085, 1093, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_1 :
    m7a_19bbb_odBoxOk 3
      ⟨1093, 1101, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_2 :
    m7a_19bbb_odBoxOk 3
      ⟨1101, 1109, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_3 :
    m7a_19bbb_odBoxOk 3
      ⟨1109, 1117, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_4 :
    m7a_19bbb_odBoxOk 3
      ⟨1117, 1125, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_5 :
    m7a_19bbb_odBoxOk 3
      ⟨1125, 1133, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_6 :
    m7a_19bbb_odBoxOk 3
      ⟨1133, 1141, 256, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_7 :
    m7a_19bbb_odBoxOk 3
      ⟨1141, 1145, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_8 :
    m7a_19bbb_odBoxOk 3
      ⟨1145, 1149, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_9 :
    m7a_19bbb_odBoxOk 3
      ⟨1149, 1153, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_10 :
    m7a_19bbb_odBoxOk 3
      ⟨1153, 1155, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_11 :
    m7a_19bbb_odBoxOk 3
      ⟨1155, 1157, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_12 :
    m7a_19bbb_odBoxOk 3
      ⟨1157, 1159, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_13 :
    m7a_19bbb_odBoxOk 3
      ⟨1159, 1161, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_14 :
    m7a_19bbb_odBoxOk 3
      ⟨1161, 1163, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_15 :
    m7a_19bbb_odBoxOk 3
      ⟨1163, 1165, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_16 :
    m7a_19bbb_odBoxOk 3
      ⟨1165, 1167, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_17 :
    m7a_19bbb_odBoxOk 3
      ⟨1167, 1171, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_18 :
    m7a_19bbb_odBoxOk 3
      ⟨1171, 1175, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_19 :
    m7a_19bbb_odBoxOk 3
      ⟨1175, 1179, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_20 :
    m7a_19bbb_odBoxOk 3
      ⟨1179, 1183, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_21 :
    m7a_19bbb_odBoxOk 3
      ⟨1183, 1187, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_22 :
    m7a_19bbb_odBoxOk 3
      ⟨1187, 1191, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_23 :
    m7a_19bbb_odBoxOk 3
      ⟨1191, 1195, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_24 :
    m7a_19bbb_odBoxOk 3
      ⟨1195, 1199, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_25 :
    m7a_19bbb_odBoxOk 3
      ⟨1199, 1203, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_26 :
    m7a_19bbb_odBoxOk 3
      ⟨1203, 1207, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_27 :
    m7a_19bbb_odBoxOk 3
      ⟨1207, 1211, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_28 :
    m7a_19bbb_odBoxOk 3
      ⟨1211, 1219, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_29 :
    m7a_19bbb_odBoxOk 3
      ⟨1219, 1227, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_30 :
    m7a_19bbb_odBoxOk 3
      ⟨1227, 1235, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_31 :
    m7a_19bbb_odBoxOk 3
      ⟨1235, 1243, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_32 :
    m7a_19bbb_odBoxOk 3
      ⟨1243, 1251, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_33 :
    m7a_19bbb_odBoxOk 3
      ⟨1251, 1259, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_34 :
    m7a_19bbb_odBoxOk 3
      ⟨1259, 1267, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_35 :
    m7a_19bbb_odBoxOk 3
      ⟨1267, 1275, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od3_g0_36 :
    m7a_19bbb_odBoxOk 3
      ⟨1275, 1285, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_19bbb_od3_g0_boxes : List OddFastBox :=
  [⟨1085, 1093, 256, 44, 12, 1, true⟩, ⟨1093, 1101, 256, 44, 12, 1, true⟩,
   ⟨1101, 1109, 256, 44, 12, 1, true⟩, ⟨1109, 1117, 256, 44, 12, 1, true⟩,
   ⟨1117, 1125, 256, 44, 13, 1, true⟩, ⟨1125, 1133, 256, 44, 14, 1, true⟩,
   ⟨1133, 1141, 256, 44, 15, 4, true⟩, ⟨1141, 1145, 256, 44, 13, 1, true⟩,
   ⟨1145, 1149, 256, 44, 13, 1, true⟩, ⟨1149, 1153, 256, 44, 14, 1, true⟩,
   ⟨1153, 1155, 256, 44, 13, 1, false⟩, ⟨1155, 1157, 256, 44, 13, 1, false⟩,
   ⟨1157, 1159, 256, 44, 13, 1, false⟩, ⟨1159, 1161, 256, 44, 13, 1, false⟩,
   ⟨1161, 1163, 256, 44, 13, 1, false⟩, ⟨1163, 1165, 256, 44, 13, 1, false⟩,
   ⟨1165, 1167, 256, 44, 13, 1, false⟩, ⟨1167, 1171, 256, 44, 16, 1, false⟩,
   ⟨1171, 1175, 256, 44, 15, 1, false⟩, ⟨1175, 1179, 256, 44, 14, 1, false⟩,
   ⟨1179, 1183, 256, 44, 14, 1, false⟩, ⟨1183, 1187, 256, 44, 13, 1, false⟩,
   ⟨1187, 1191, 256, 44, 13, 1, false⟩, ⟨1191, 1195, 256, 44, 12, 1, false⟩,
   ⟨1195, 1199, 256, 44, 12, 1, false⟩, ⟨1199, 1203, 256, 44, 12, 1, false⟩,
   ⟨1203, 1207, 256, 44, 12, 1, false⟩, ⟨1207, 1211, 256, 44, 12, 1, false⟩,
   ⟨1211, 1219, 256, 44, 14, 1, false⟩, ⟨1219, 1227, 256, 44, 12, 1, false⟩,
   ⟨1227, 1235, 256, 44, 12, 1, false⟩, ⟨1235, 1243, 256, 44, 12, 1, false⟩,
   ⟨1243, 1251, 256, 44, 11, 1, false⟩, ⟨1251, 1259, 256, 44, 11, 1, false⟩,
   ⟨1259, 1267, 256, 44, 11, 1, false⟩, ⟨1267, 1275, 256, 44, 11, 1, false⟩,
   ⟨1275, 1285, 256, 44, 11, 1, false⟩]
private theorem m7a_19bbb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_19bbb_pPos m7a_19bbb_pNeg m7a_19bbb_pPosCol m7a_19bbb_pNegCol
      2057 2060 4835 4840 4000 3 48 1 1285 256 1085 256 m7a_19bbb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od3_g0_36 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_19bbb_od3_g0 :
    OnRect 2057 2060 4835 4840 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_19bbb_alpha 48 1 3
        1085 256 1285 256) :=
  m7a_19bbb_gOddSeg 3 1085 256 (by decide) 1285 256 (by decide)
    m7a_19bbb_od3_g0_boxes rfl m7a_19bbb_od3_g0_ok

private theorem m7a_19bbb_od5_g0_0 :
    m7a_19bbb_odBoxOk 5
      ⟨1633, 1641, 256, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od5_g0_1 :
    m7a_19bbb_odBoxOk 5
      ⟨1641, 1649, 256, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od5_g0_2 :
    m7a_19bbb_odBoxOk 5
      ⟨1649, 1657, 256, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od5_g0_3 :
    m7a_19bbb_odBoxOk 5
      ⟨1657, 1665, 256, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od5_g0_4 :
    m7a_19bbb_odBoxOk 5
      ⟨1665, 1673, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od5_g0_5 :
    m7a_19bbb_odBoxOk 5
      ⟨1673, 1681, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od5_g0_6 :
    m7a_19bbb_odBoxOk 5
      ⟨1681, 1689, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19bbb_od5_g0_7 :
    m7a_19bbb_odBoxOk 5
      ⟨1689, 1697, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_19bbb_od5_g0_boxes : List OddFastBox :=
  [⟨1633, 1641, 256, 42, 12, 1, true⟩, ⟨1641, 1649, 256, 42, 12, 1, true⟩,
   ⟨1649, 1657, 256, 42, 12, 1, true⟩, ⟨1657, 1665, 256, 42, 12, 1, true⟩,
   ⟨1665, 1673, 256, 42, 14, 1, false⟩, ⟨1673, 1681, 256, 42, 12, 1, false⟩,
   ⟨1681, 1689, 256, 42, 11, 1, false⟩, ⟨1689, 1697, 256, 42, 11, 1, false⟩]
private theorem m7a_19bbb_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_19bbb_pPos m7a_19bbb_pNeg m7a_19bbb_pPosCol m7a_19bbb_pNegCol
      2057 2060 4835 4840 4000 5 48 1 1697 256 1633 256 m7a_19bbb_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_19bbb_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_19bbb_od5_g0 :
    OnRect 2057 2060 4835 4840 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_19bbb_alpha 48 1 5
        1633 256 1697 256) :=
  m7a_19bbb_gOddSeg 5 1633 256 (by decide) 1697 256 (by decide)
    m7a_19bbb_od5_g0_boxes rfl m7a_19bbb_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
