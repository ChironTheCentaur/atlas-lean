/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM05Core

/-!
# Tile-level gap boxes for `b6rsm_05` (windows the parent `pcp115` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6rsm_05_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6rsm_05_m11 b6rsm_05_m12 b6rsm_05_m22
      b6rsm_05_m11Col b6rsm_05_m12Col b6rsm_05_m22Col
      b6rsm_05_hsI b6rsm_05_hσI b6rsm_05_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20705 20710 55988 55996 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6rsm_05_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6rsm_05_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6rsm_05_m11 b6rsm_05_m12 b6rsm_05_m22
    b6rsm_05_m11Col b6rsm_05_m12Col b6rsm_05_m22Col
    (by decide) (by decide) (by decide) b6rsm_05_mat_ok
    b6rsm_05_m11Col_ok b6rsm_05_m12Col_ok b6rsm_05_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6rsm_05_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6rsm_05_pPos b6rsm_05_pNeg
      b6rsm_05_pPosCol b6rsm_05_pNegCol
      20705 20710 55988 55996 40000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20705 20710 55988 55996 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6rsm_05_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6rsm_05_δ0I.Mem s35_scale
      (((55988 + 55996 - (20705 + 20710) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6rsm_05_hδI.Mem s35_scale
      (((55996 - 55988 + (20710 - 20705) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6rsm_05_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6rsm_05_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6rsm_05_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6rsm_05_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6rsm_05_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6rsm_05_psi_ok
    b6rsm_05_pPosCol_ok b6rsm_05_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h

end Bootstrap3D
end Criticality
end Ising
end StatMech
