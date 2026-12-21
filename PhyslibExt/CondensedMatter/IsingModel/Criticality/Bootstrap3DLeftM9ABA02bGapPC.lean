/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02bCore

/-!
# Tile-level gap boxes for `m9aba_02b` (windows the parent `pcp123` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9aba_02b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9aba_02b_m11 m9aba_02b_m12 m9aba_02b_m22
      m9aba_02b_m11Col m9aba_02b_m12Col m9aba_02b_m22Col
      m9aba_02b_hsI m9aba_02b_hσI m9aba_02b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 8248 8256 22010 22035 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aba_02b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9aba_02b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9aba_02b_m11 m9aba_02b_m12 m9aba_02b_m22
    m9aba_02b_m11Col m9aba_02b_m12Col m9aba_02b_m22Col
    (by decide) (by decide) (by decide) m9aba_02b_mat_ok
    m9aba_02b_m11Col_ok m9aba_02b_m12Col_ok m9aba_02b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9aba_02b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9aba_02b_pPos m9aba_02b_pNeg
      m9aba_02b_pPosCol m9aba_02b_pNegCol
      8248 8256 22010 22035 16000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 8248 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aba_02b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9aba_02b_δ0I.Mem s35_scale
      (((22010 + 22035 - (8248 + 8256) : ℤ) : ℝ) / ((2 * 16000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9aba_02b_hδI.Mem s35_scale
      (((22035 - 22010 + (8256 - 8248) : ℤ) : ℝ) / ((2 * 16000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9aba_02b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9aba_02b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9aba_02b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9aba_02b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9aba_02b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9aba_02b_psi_ok
    m9aba_02b_pPosCol_ok m9aba_02b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h

end Bootstrap3D
end Criticality
end Ising
end StatMech
