/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A17baaCore

/-!
# Tile-level gap boxes for `m7a_17baa` (windows the parent `pcp129` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_17baa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_17baa_m11 m7a_17baa_m12 m7a_17baa_m22
      m7a_17baa_m11Col m7a_17baa_m12Col m7a_17baa_m22Col
      m7a_17baa_hsI m7a_17baa_hσI m7a_17baa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2048 2051 5150 5155 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_17baa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_17baa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_17baa_m11 m7a_17baa_m12 m7a_17baa_m22
    m7a_17baa_m11Col m7a_17baa_m12Col m7a_17baa_m22Col
    (by decide) (by decide) (by decide) m7a_17baa_mat_ok
    m7a_17baa_m11Col_ok m7a_17baa_m12Col_ok m7a_17baa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_17baa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_17baa_pPos m7a_17baa_pNeg
      m7a_17baa_pPosCol m7a_17baa_pNegCol
      2048 2051 5150 5155 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_17baa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_17baa_δ0I.Mem s35_scale
      (((5150 + 5155 - (2048 + 2051) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_17baa_hδI.Mem s35_scale
      (((5155 - 5150 + (2051 - 2048) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_17baa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_17baa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_17baa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_17baa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_17baa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_17baa_psi_ok
    m7a_17baa_pPosCol_ok m7a_17baa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h

end Bootstrap3D
end Criticality
end Ising
end StatMech
