/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababaCore

/-!
# Tile-level gap boxes for `b4_00ababa` (windows the parent `pcp111` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b4_00ababa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b4_00ababa_m11 b4_00ababa_m12 b4_00ababa_m22
      b4_00ababa_m11Col b4_00ababa_m12Col b4_00ababa_m22Col
      b4_00ababa_hsI b4_00ababa_hσI b4_00ababa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20722 20736 52800 52825 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b4_00ababa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b4_00ababa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b4_00ababa_m11 b4_00ababa_m12 b4_00ababa_m22
    b4_00ababa_m11Col b4_00ababa_m12Col b4_00ababa_m22Col
    (by decide) (by decide) (by decide) b4_00ababa_mat_ok
    b4_00ababa_m11Col_ok b4_00ababa_m12Col_ok b4_00ababa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b4_00ababa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b4_00ababa_pPos b4_00ababa_pNeg
      b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20722 20736 52800 52825 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_00ababa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b4_00ababa_δ0I.Mem s35_scale
      (((52800 + 52825 - (20722 + 20736) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b4_00ababa_hδI.Mem s35_scale
      (((52825 - 52800 + (20736 - 20722) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b4_00ababa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b4_00ababa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b4_00ababa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b4_00ababa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b4_00ababa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b4_00ababa_psi_ok
    b4_00ababa_pPosCol_ok b4_00ababa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b4_00ababa_od2_g0_0 :
    b4_00ababa_odBoxOk 2
      ⟨3541, 3557, 1024, 45, 16, 1, true⟩ = true := by
  decide +kernel
private def b4_00ababa_od2_g0_boxes : List OddFastBox :=
  [⟨3541, 3557, 1024, 45, 16, 1, true⟩]
private theorem b4_00ababa_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 2 48 1 3557 1024 3541 1024 b4_00ababa_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_00ababa_od2_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b4_00ababa_od2_g0 :
    OnRect 20722 20736 52800 52825 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_00ababa_alpha 48 1 2
        3541 1024 3557 1024) :=
  b4_00ababa_gOddSeg 2 3541 1024 (by decide) 3557 1024 (by decide)
    b4_00ababa_od2_g0_boxes rfl b4_00ababa_od2_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
