/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5A5SH00Core

/-!
# Tile-level gap boxes for `b5a5sh_00` (windows the parent `pcp124` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b5a5sh_00_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b5a5sh_00_m11 b5a5sh_00_m12 b5a5sh_00_m22
      b5a5sh_00_m11Col b5a5sh_00_m12Col b5a5sh_00_m22Col
      b5a5sh_00_hsI b5a5sh_00_hσI b5a5sh_00_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 62040 62082 165850 165935 120000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5a5sh_00_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b5a5sh_00_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b5a5sh_00_m11 b5a5sh_00_m12 b5a5sh_00_m22
    b5a5sh_00_m11Col b5a5sh_00_m12Col b5a5sh_00_m22Col
    (by decide) (by decide) (by decide) b5a5sh_00_mat_ok
    b5a5sh_00_m11Col_ok b5a5sh_00_m12Col_ok b5a5sh_00_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b5a5sh_00_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b5a5sh_00_pPos b5a5sh_00_pNeg
      b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 62040 62082 165850 165935 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5a5sh_00_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b5a5sh_00_δ0I.Mem s35_scale
      (((165850 + 165935 - (62040 + 62082) : ℤ) : ℝ) / ((2 * 120000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b5a5sh_00_hδI.Mem s35_scale
      (((165935 - 165850 + (62082 - 62040) : ℤ) : ℝ) / ((2 * 120000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b5a5sh_00_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b5a5sh_00_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b5a5sh_00_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b5a5sh_00_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b5a5sh_00_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b5a5sh_00_psi_ok
    b5a5sh_00_pPosCol_ok b5a5sh_00_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h

end Bootstrap3D
end Criticality
end Ising
end StatMech
