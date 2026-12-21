/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A17bababCore

/-!
# Tile-level gap boxes for `m7a_17babab` (windows the parent `pcp130` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_17babab_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_17babab_m11 m7a_17babab_m12 m7a_17babab_m22
      m7a_17babab_m11Col m7a_17babab_m12Col m7a_17babab_m22Col
      m7a_17babab_hsI m7a_17babab_hσI m7a_17babab_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4096 4099 10315 10320 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_17babab_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_17babab_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_17babab_m11 m7a_17babab_m12 m7a_17babab_m22
    m7a_17babab_m11Col m7a_17babab_m12Col m7a_17babab_m22Col
    (by decide) (by decide) (by decide) m7a_17babab_mat_ok
    m7a_17babab_m11Col_ok m7a_17babab_m12Col_ok m7a_17babab_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_17babab_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_17babab_pPos m7a_17babab_pNeg
      m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4096 4099 10315 10320 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_17babab_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_17babab_δ0I.Mem s35_scale
      (((10315 + 10320 - (4096 + 4099) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_17babab_hδI.Mem s35_scale
      (((10320 - 10315 + (4099 - 4096) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_17babab_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_17babab_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_17babab_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_17babab_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_17babab_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_17babab_psi_ok
    m7a_17babab_pPosCol_ok m7a_17babab_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h

end Bootstrap3D
end Criticality
end Ising
end StatMech
