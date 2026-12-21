/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbCore

/-!
# Tile-level gap boxes for `b3a_09bbb` (windows the parent `pcp110` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b3a_09bbb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b3a_09bbb_m11 b3a_09bbb_m12 b3a_09bbb_m22
      b3a_09bbb_m11Col b3a_09bbb_m12Col b3a_09bbb_m22Col
      b3a_09bbb_hsI b3a_09bbb_hσI b3a_09bbb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5177 5184 12585 12600 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3a_09bbb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3a_09bbb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b3a_09bbb_m11 b3a_09bbb_m12 b3a_09bbb_m22
    b3a_09bbb_m11Col b3a_09bbb_m12Col b3a_09bbb_m22Col
    (by decide) (by decide) (by decide) b3a_09bbb_mat_ok
    b3a_09bbb_m11Col_ok b3a_09bbb_m12Col_ok b3a_09bbb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b3a_09bbb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b3a_09bbb_pPos b3a_09bbb_pNeg
      b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5177 5184 12585 12600 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_09bbb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b3a_09bbb_δ0I.Mem s35_scale
      (((12585 + 12600 - (5177 + 5184) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b3a_09bbb_hδI.Mem s35_scale
      (((12600 - 12585 + (5184 - 5177) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3a_09bbb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3a_09bbb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b3a_09bbb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b3a_09bbb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3a_09bbb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b3a_09bbb_psi_ok
    b3a_09bbb_pPosCol_ok b3a_09bbb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h

end Bootstrap3D
end Criticality
end Ising
end StatMech
