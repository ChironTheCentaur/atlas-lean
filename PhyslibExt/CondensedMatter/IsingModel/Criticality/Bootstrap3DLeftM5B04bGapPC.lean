/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B04bCore

/-!
# Tile-level gap boxes for `m5b_04b` (windows the parent `pcp128` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m5b_04b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m5b_04b_m11 m5b_04b_m12 m5b_04b_m22
      m5b_04b_m11Col m5b_04b_m12Col m5b_04b_m22Col
      m5b_04b_hsI m5b_04b_hσI m5b_04b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1018 1021 2525 2530 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_04b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_04b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m5b_04b_m11 m5b_04b_m12 m5b_04b_m22
    m5b_04b_m11Col m5b_04b_m12Col m5b_04b_m22Col
    (by decide) (by decide) (by decide) m5b_04b_mat_ok
    m5b_04b_m11Col_ok m5b_04b_m12Col_ok m5b_04b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m5b_04b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m5b_04b_pPos m5b_04b_pNeg
      m5b_04b_pPosCol m5b_04b_pNegCol
      1018 1021 2525 2530 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1018 1021 2525 2530 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_04b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m5b_04b_δ0I.Mem s35_scale
      (((2525 + 2530 - (1018 + 1021) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m5b_04b_hδI.Mem s35_scale
      (((2530 - 2525 + (1021 - 1018) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_04b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_04b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m5b_04b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m5b_04b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_04b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m5b_04b_psi_ok
    m5b_04b_pPosCol_ok m5b_04b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h

end Bootstrap3D
end Criticality
end Ising
end StatMech
