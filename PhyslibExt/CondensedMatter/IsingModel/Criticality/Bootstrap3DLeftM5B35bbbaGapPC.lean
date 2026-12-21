/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbaCore

/-!
# Tile-level gap boxes for `m5b_35bbba` (windows the parent `pcp118` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m5b_35bbba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m5b_35bbba_m11 m5b_35bbba_m12 m5b_35bbba_m22
      m5b_35bbba_m11Col m5b_35bbba_m12Col m5b_35bbba_m22Col
      m5b_35bbba_hsI m5b_35bbba_hσI m5b_35bbba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4090 4093 10630 10640 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_35bbba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_35bbba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m5b_35bbba_m11 m5b_35bbba_m12 m5b_35bbba_m22
    m5b_35bbba_m11Col m5b_35bbba_m12Col m5b_35bbba_m22Col
    (by decide) (by decide) (by decide) m5b_35bbba_mat_ok
    m5b_35bbba_m11Col_ok m5b_35bbba_m12Col_ok m5b_35bbba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m5b_35bbba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m5b_35bbba_pPos m5b_35bbba_pNeg
      m5b_35bbba_pPosCol m5b_35bbba_pNegCol
      4090 4093 10630 10640 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4090 4093 10630 10640 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_35bbba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m5b_35bbba_δ0I.Mem s35_scale
      (((10630 + 10640 - (4090 + 4093) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m5b_35bbba_hδI.Mem s35_scale
      (((10640 - 10630 + (4093 - 4090) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_35bbba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_35bbba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m5b_35bbba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m5b_35bbba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_35bbba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m5b_35bbba_psi_ok
    m5b_35bbba_pPosCol_ok m5b_35bbba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h

end Bootstrap3D
end Criticality
end Ising
end StatMech
