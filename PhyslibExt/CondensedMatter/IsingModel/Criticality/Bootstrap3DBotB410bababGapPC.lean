/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bababCore

/-!
# Tile-level gap boxes for `b4_10babab` (windows the parent `pcp127` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b4_10babab_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b4_10babab_m11 b4_10babab_m12 b4_10babab_m22
      b4_10babab_m11Col b4_10babab_m12Col b4_10babab_m22Col
      b4_10babab_hsI b4_10babab_hσI b4_10babab_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20680 20694 54975 55000 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b4_10babab_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b4_10babab_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b4_10babab_m11 b4_10babab_m12 b4_10babab_m22
    b4_10babab_m11Col b4_10babab_m12Col b4_10babab_m22Col
    (by decide) (by decide) (by decide) b4_10babab_mat_ok
    b4_10babab_m11Col_ok b4_10babab_m12Col_ok b4_10babab_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b4_10babab_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b4_10babab_pPos b4_10babab_pNeg
      b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20680 20694 54975 55000 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_10babab_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b4_10babab_δ0I.Mem s35_scale
      (((54975 + 55000 - (20680 + 20694) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b4_10babab_hδI.Mem s35_scale
      (((55000 - 54975 + (20694 - 20680) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b4_10babab_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b4_10babab_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b4_10babab_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b4_10babab_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b4_10babab_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b4_10babab_psi_ok
    b4_10babab_pPosCol_ok b4_10babab_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h

end Bootstrap3D
end Criticality
end Ising
end StatMech
