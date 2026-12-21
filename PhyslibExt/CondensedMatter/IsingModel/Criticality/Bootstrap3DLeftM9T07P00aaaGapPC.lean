/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaCore

/-!
# Tile-level gap boxes for `m9t07p_00aaa` (windows the parent `pcp106` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t07p_00aaa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
      m9t07p_00aaa_m11Col m9t07p_00aaa_m12Col m9t07p_00aaa_m22Col
      m9t07p_00aaa_hsI m9t07p_00aaa_hσI m9t07p_00aaa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2060 2061 5586 5587 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t07p_00aaa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t07p_00aaa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
    m9t07p_00aaa_m11Col m9t07p_00aaa_m12Col m9t07p_00aaa_m22Col
    (by decide) (by decide) (by decide) m9t07p_00aaa_mat_ok
    m9t07p_00aaa_m11Col_ok m9t07p_00aaa_m12Col_ok m9t07p_00aaa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t07p_00aaa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t07p_00aaa_pPos m9t07p_00aaa_pNeg
      m9t07p_00aaa_pPosCol m9t07p_00aaa_pNegCol
      2060 2061 5586 5587 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2060 2061 5586 5587 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t07p_00aaa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t07p_00aaa_δ0I.Mem s35_scale
      (((5586 + 5587 - (2060 + 2061) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t07p_00aaa_hδI.Mem s35_scale
      (((5587 - 5586 + (2061 - 2060) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t07p_00aaa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t07p_00aaa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t07p_00aaa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t07p_00aaa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t07p_00aaa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t07p_00aaa_psi_ok
    m9t07p_00aaa_pPosCol_ok m9t07p_00aaa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h

end Bootstrap3D
end Criticality
end Ising
end StatMech
