/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ01Core

/-!
# Tile-level gap boxes for `b6rq_01` (windows the parent `pcp073` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6rq_01_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6rq_01_m11 b6rq_01_m12 b6rq_01_m22
      b6rq_01_m11Col b6rq_01_m12Col b6rq_01_m22Col
      b6rq_01_hsI b6rq_01_hσI b6rq_01_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 10340 10347 27920 27924 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6rq_01_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6rq_01_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6rq_01_m11 b6rq_01_m12 b6rq_01_m22
    b6rq_01_m11Col b6rq_01_m12Col b6rq_01_m22Col
    (by decide) (by decide) (by decide) b6rq_01_mat_ok
    b6rq_01_m11Col_ok b6rq_01_m12Col_ok b6rq_01_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6rq_01_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6rq_01_pPos b6rq_01_pNeg
      b6rq_01_pPosCol b6rq_01_pNegCol
      10340 10347 27920 27924 20000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 10340 10347 27920 27924 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6rq_01_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6rq_01_δ0I.Mem s35_scale
      (((27920 + 27924 - (10340 + 10347) : ℤ) : ℝ) / ((2 * 20000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6rq_01_hδI.Mem s35_scale
      (((27924 - 27920 + (10347 - 10340) : ℤ) : ℝ) / ((2 * 20000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6rq_01_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6rq_01_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6rq_01_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6rq_01_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6rq_01_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6rq_01_psi_ok
    b6rq_01_pPosCol_ok b6rq_01_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h

end Bootstrap3D
end Criticality
end Ising
end StatMech
