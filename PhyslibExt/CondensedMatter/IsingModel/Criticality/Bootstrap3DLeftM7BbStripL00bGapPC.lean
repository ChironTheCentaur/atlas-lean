/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbStripL00bCore

/-!
# Tile-level gap boxes for `m7bbsl_00b` (windows the parent `pcp132` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7bbsl_00b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7bbsl_00b_m11 m7bbsl_00b_m12 m7bbsl_00b_m22
      m7bbsl_00b_m11Col m7bbsl_00b_m12Col m7bbsl_00b_m22Col
      m7bbsl_00b_hsI m7bbsl_00b_hσI m7bbsl_00b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4096 4108 10845 10860 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7bbsl_00b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bbsl_00b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7bbsl_00b_m11 m7bbsl_00b_m12 m7bbsl_00b_m22
    m7bbsl_00b_m11Col m7bbsl_00b_m12Col m7bbsl_00b_m22Col
    (by decide) (by decide) (by decide) m7bbsl_00b_mat_ok
    m7bbsl_00b_m11Col_ok m7bbsl_00b_m12Col_ok m7bbsl_00b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7bbsl_00b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7bbsl_00b_pPos m7bbsl_00b_pNeg
      m7bbsl_00b_pPosCol m7bbsl_00b_pNegCol
      4096 4108 10845 10860 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4096 4108 10845 10860 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbsl_00b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7bbsl_00b_δ0I.Mem s35_scale
      (((10845 + 10860 - (4096 + 4108) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7bbsl_00b_hδI.Mem s35_scale
      (((10860 - 10845 + (4108 - 4096) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bbsl_00b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bbsl_00b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7bbsl_00b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7bbsl_00b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bbsl_00b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7bbsl_00b_psi_ok
    m7bbsl_00b_pPosCol_ok m7bbsl_00b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h

end Bootstrap3D
end Criticality
end Ising
end StatMech
