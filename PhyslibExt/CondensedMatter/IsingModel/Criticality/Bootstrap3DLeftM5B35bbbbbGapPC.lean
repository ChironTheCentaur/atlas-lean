/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbbCore

/-!
# Tile-level gap boxes for `m5b_35bbbbb` (windows the parent `pcp118` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m5b_35bbbbb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m5b_35bbbbb_m11 m5b_35bbbbb_m12 m5b_35bbbbb_m22
      m5b_35bbbbb_m11Col m5b_35bbbbb_m12Col m5b_35bbbbb_m22Col
      m5b_35bbbbb_hsI m5b_35bbbbb_hσI m5b_35bbbbb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4093 4096 10635 10640 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_35bbbbb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_35bbbbb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m5b_35bbbbb_m11 m5b_35bbbbb_m12 m5b_35bbbbb_m22
    m5b_35bbbbb_m11Col m5b_35bbbbb_m12Col m5b_35bbbbb_m22Col
    (by decide) (by decide) (by decide) m5b_35bbbbb_mat_ok
    m5b_35bbbbb_m11Col_ok m5b_35bbbbb_m12Col_ok m5b_35bbbbb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m5b_35bbbbb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m5b_35bbbbb_pPos m5b_35bbbbb_pNeg
      m5b_35bbbbb_pPosCol m5b_35bbbbb_pNegCol
      4093 4096 10635 10640 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4093 4096 10635 10640 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_35bbbbb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m5b_35bbbbb_δ0I.Mem s35_scale
      (((10635 + 10640 - (4093 + 4096) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m5b_35bbbbb_hδI.Mem s35_scale
      (((10640 - 10635 + (4096 - 4093) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_35bbbbb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_35bbbbb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m5b_35bbbbb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m5b_35bbbbb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_35bbbbb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m5b_35bbbbb_psi_ok
    m5b_35bbbbb_pPosCol_ok m5b_35bbbbb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h

end Bootstrap3D
end Criticality
end Ising
end StatMech
