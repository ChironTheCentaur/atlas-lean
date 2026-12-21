/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba13bbCore

/-!
# Tile-level gap boxes for `m7ba_13bb` (windows the parent `pcp120` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7ba_13bb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7ba_13bb_m11 m7ba_13bb_m12 m7ba_13bb_m22
      m7ba_13bb_m11Col m7ba_13bb_m12Col m7ba_13bb_m22Col
      m7ba_13bb_hsI m7ba_13bb_hσI m7ba_13bb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 5250 5260 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7ba_13bb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7ba_13bb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7ba_13bb_m11 m7ba_13bb_m12 m7ba_13bb_m22
    m7ba_13bb_m11Col m7ba_13bb_m12Col m7ba_13bb_m22Col
    (by decide) (by decide) (by decide) m7ba_13bb_mat_ok
    m7ba_13bb_m11Col_ok m7ba_13bb_m12Col_ok m7ba_13bb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7ba_13bb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7ba_13bb_pPos m7ba_13bb_pNeg
      m7ba_13bb_pPosCol m7ba_13bb_pNegCol
      2057 2060 5250 5260 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 5250 5260 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_13bb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7ba_13bb_δ0I.Mem s35_scale
      (((5250 + 5260 - (2057 + 2060) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7ba_13bb_hδI.Mem s35_scale
      (((5260 - 5250 + (2060 - 2057) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7ba_13bb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7ba_13bb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7ba_13bb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7ba_13bb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7ba_13bb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7ba_13bb_psi_ok
    m7ba_13bb_pPosCol_ok m7ba_13bb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7ba_13bb_od4_g0_0 :
    m7ba_13bb_odBoxOk 4
      ⟨6191, 6199, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_g0_1 :
    m7ba_13bb_odBoxOk 4
      ⟨6199, 6203, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_g0_2 :
    m7ba_13bb_odBoxOk 4
      ⟨6203, 6207, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_g0_3 :
    m7ba_13bb_odBoxOk 4
      ⟨6207, 6211, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_g0_4 :
    m7ba_13bb_odBoxOk 4
      ⟨6211, 6213, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_g0_5 :
    m7ba_13bb_odBoxOk 4
      ⟨6213, 6215, 1024, 48, 16, 2, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_g0_6 :
    m7ba_13bb_odBoxOk 4
      ⟨6215, 6217, 1024, 48, 16, 2, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_g0_7 :
    m7ba_13bb_odBoxOk 4
      ⟨6217, 6221, 1024, 48, 19, 2, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_g0_8 :
    m7ba_13bb_odBoxOk 4
      ⟨6221, 6225, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_g0_9 :
    m7ba_13bb_odBoxOk 4
      ⟨6225, 6233, 1024, 42, 17, 2, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_g0_10 :
    m7ba_13bb_odBoxOk 4
      ⟨6233, 6241, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_g0_11 :
    m7ba_13bb_odBoxOk 4
      ⟨6241, 6255, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def m7ba_13bb_od4_g0_boxes : List OddFastBox :=
  [⟨6191, 6199, 1024, 42, 14, 1, false⟩, ⟨6199, 6203, 1024, 48, 13, 1, false⟩,
   ⟨6203, 6207, 1024, 48, 14, 1, false⟩, ⟨6207, 6211, 1024, 48, 16, 1, false⟩,
   ⟨6211, 6213, 1024, 48, 16, 1, false⟩, ⟨6213, 6215, 1024, 48, 16, 2, false⟩,
   ⟨6215, 6217, 1024, 48, 16, 2, false⟩, ⟨6217, 6221, 1024, 48, 19, 2, false⟩,
   ⟨6221, 6225, 1024, 48, 16, 1, false⟩, ⟨6225, 6233, 1024, 42, 17, 2, false⟩,
   ⟨6233, 6241, 1024, 42, 13, 1, false⟩, ⟨6241, 6255, 1024, 42, 14, 1, false⟩]
private theorem m7ba_13bb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_13bb_pPos m7ba_13bb_pNeg m7ba_13bb_pPosCol m7ba_13bb_pNegCol
      2057 2060 5250 5260 4000 4 48 1 6255 1024 6191 1024 m7ba_13bb_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_13bb_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_13bb_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_13bb_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_13bb_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_13bb_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_13bb_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_13bb_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_13bb_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_13bb_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_13bb_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_13bb_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_13bb_od4_g0_11 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_13bb_od4_g0 :
    OnRect 2057 2060 5250 5260 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_13bb_alpha 48 1 4
        6191 1024 6255 1024) :=
  m7ba_13bb_gOddSeg 4 6191 1024 (by decide) 6255 1024 (by decide)
    m7ba_13bb_od4_g0_boxes rfl m7ba_13bb_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
