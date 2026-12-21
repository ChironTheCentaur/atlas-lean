/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo01bCore

/-!
# Tile-level gap boxes for `m7bblo_01b` (windows the parent `pcp122` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7bblo_01b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7bblo_01b_m11 m7bblo_01b_m12 m7bblo_01b_m22
      m7bblo_01b_m11Col m7bblo_01b_m12Col m7bblo_01b_m22Col
      m7bblo_01b_hsI m7bblo_01b_hσI m7bblo_01b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4096 4108 10725 10740 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7bblo_01b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bblo_01b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7bblo_01b_m11 m7bblo_01b_m12 m7bblo_01b_m22
    m7bblo_01b_m11Col m7bblo_01b_m12Col m7bblo_01b_m22Col
    (by decide) (by decide) (by decide) m7bblo_01b_mat_ok
    m7bblo_01b_m11Col_ok m7bblo_01b_m12Col_ok m7bblo_01b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7bblo_01b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7bblo_01b_pPos m7bblo_01b_pNeg
      m7bblo_01b_pPosCol m7bblo_01b_pNegCol
      4096 4108 10725 10740 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4096 4108 10725 10740 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bblo_01b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7bblo_01b_δ0I.Mem s35_scale
      (((10725 + 10740 - (4096 + 4108) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7bblo_01b_hδI.Mem s35_scale
      (((10740 - 10725 + (4108 - 4096) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bblo_01b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bblo_01b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7bblo_01b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7bblo_01b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bblo_01b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7bblo_01b_psi_ok
    m7bblo_01b_pPosCol_ok m7bblo_01b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7bblo_01b_od2_g0_0 :
    m7bblo_01b_odBoxOk 2
      ⟨2177, 2186, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_od2_g0_1 :
    m7bblo_01b_odBoxOk 2
      ⟨2186, 2195, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_od2_g0_2 :
    m7bblo_01b_odBoxOk 2
      ⟨2195, 2204, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_od2_g0_3 :
    m7bblo_01b_odBoxOk 2
      ⟨2204, 2213, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_od2_g0_4 :
    m7bblo_01b_odBoxOk 2
      ⟨2213, 2222, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_od2_g0_5 :
    m7bblo_01b_odBoxOk 2
      ⟨2222, 2231, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_od2_g0_6 :
    m7bblo_01b_odBoxOk 2
      ⟨2231, 2240, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_od2_g0_7 :
    m7bblo_01b_odBoxOk 2
      ⟨2240, 2249, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_od2_g0_8 :
    m7bblo_01b_odBoxOk 2
      ⟨2249, 2258, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_od2_g0_9 :
    m7bblo_01b_odBoxOk 2
      ⟨2258, 2267, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_od2_g0_10 :
    m7bblo_01b_odBoxOk 2
      ⟨2267, 2276, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_od2_g0_11 :
    m7bblo_01b_odBoxOk 2
      ⟨2276, 2285, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_od2_g0_12 :
    m7bblo_01b_odBoxOk 2
      ⟨2285, 2294, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_od2_g0_13 :
    m7bblo_01b_odBoxOk 2
      ⟨2294, 2303, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_od2_g0_14 :
    m7bblo_01b_odBoxOk 2
      ⟨2303, 2312, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_od2_g0_15 :
    m7bblo_01b_odBoxOk 2
      ⟨2312, 2321, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m7bblo_01b_od2_g0_boxes : List OddFastBox :=
  [⟨2177, 2186, 512, 44, 13, 1, false⟩, ⟨2186, 2195, 512, 44, 13, 1, false⟩,
   ⟨2195, 2204, 512, 44, 13, 1, false⟩, ⟨2204, 2213, 512, 44, 13, 1, false⟩,
   ⟨2213, 2222, 512, 44, 13, 1, false⟩, ⟨2222, 2231, 512, 44, 13, 1, false⟩,
   ⟨2231, 2240, 512, 44, 13, 1, false⟩, ⟨2240, 2249, 512, 44, 13, 1, false⟩,
   ⟨2249, 2258, 512, 44, 13, 1, false⟩, ⟨2258, 2267, 512, 44, 13, 1, false⟩,
   ⟨2267, 2276, 512, 44, 13, 1, false⟩, ⟨2276, 2285, 512, 44, 13, 1, false⟩,
   ⟨2285, 2294, 512, 44, 13, 1, false⟩, ⟨2294, 2303, 512, 44, 13, 1, false⟩,
   ⟨2303, 2312, 512, 44, 13, 1, false⟩, ⟨2312, 2321, 512, 44, 13, 1, false⟩]
private theorem m7bblo_01b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bblo_01b_pPos m7bblo_01b_pNeg m7bblo_01b_pPosCol m7bblo_01b_pNegCol
      4096 4108 10725 10740 8000 2 48 1 2321 512 2177 512 m7bblo_01b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bblo_01b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_01b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_01b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_01b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_01b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_01b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_01b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_01b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_01b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_01b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_01b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_01b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_01b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_01b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_01b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_01b_od2_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m7bblo_01b_od2_g0 :
    OnRect 4096 4108 10725 10740 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bblo_01b_alpha 48 1 2
        2177 512 2321 512) :=
  m7bblo_01b_gOddSeg 2 2177 512 (by decide) 2321 512 (by decide)
    m7bblo_01b_od2_g0_boxes rfl m7bblo_01b_od2_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
