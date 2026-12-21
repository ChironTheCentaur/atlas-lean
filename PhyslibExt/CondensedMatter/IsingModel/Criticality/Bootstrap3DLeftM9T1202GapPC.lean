/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1202Core

/-!
# Tile-level gap boxes for `m9t12_02` (windows the parent `pcp030` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t12_02_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t12_02_m11 m9t12_02_m12 m9t12_02_m22
      m9t12_02_m11Col m9t12_02_m12Col m9t12_02_m22Col
      m9t12_02_hsI m9t12_02_hσI m9t12_02_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1030 1032 2814 2815 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t12_02_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t12_02_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t12_02_m11 m9t12_02_m12 m9t12_02_m22
    m9t12_02_m11Col m9t12_02_m12Col m9t12_02_m22Col
    (by decide) (by decide) (by decide) m9t12_02_mat_ok
    m9t12_02_m11Col_ok m9t12_02_m12Col_ok m9t12_02_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t12_02_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t12_02_pPos m9t12_02_pNeg
      m9t12_02_pPosCol m9t12_02_pNegCol
      1030 1032 2814 2815 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1030 1032 2814 2815 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_02_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t12_02_δ0I.Mem s35_scale
      (((2814 + 2815 - (1030 + 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t12_02_hδI.Mem s35_scale
      (((2815 - 2814 + (1032 - 1030) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t12_02_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t12_02_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t12_02_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t12_02_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t12_02_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t12_02_psi_ok
    m9t12_02_pPosCol_ok m9t12_02_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t12_02_od1_g0_0 :
    m9t12_02_odBoxOk 1
      ⟨819, 826, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od1_g0_1 :
    m9t12_02_odBoxOk 1
      ⟨826, 833, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od1_g0_2 :
    m9t12_02_odBoxOk 1
      ⟨833, 840, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od1_g0_3 :
    m9t12_02_odBoxOk 1
      ⟨840, 847, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t12_02_od1_g0_boxes : List OddFastBox :=
  [⟨819, 826, 256, 45, 13, 1, false⟩, ⟨826, 833, 256, 45, 13, 1, false⟩,
   ⟨833, 840, 256, 45, 13, 1, false⟩, ⟨840, 847, 256, 45, 13, 1, false⟩]
private theorem m9t12_02_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t12_02_pPos m9t12_02_pNeg m9t12_02_pPosCol m9t12_02_pNegCol
      1030 1032 2814 2815 2000 1 48 1 847 256 819 256 m9t12_02_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od1_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9t12_02_od1_g0 :
    OnRect 1030 1032 2814 2815 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_02_alpha 48 1 1
        819 256 847 256) :=
  m9t12_02_gOddSeg 1 819 256 (by decide) 847 256 (by decide)
    m9t12_02_od1_g0_boxes rfl m9t12_02_od1_g0_ok

private theorem m9t12_02_od2_g0_0 :
    m9t12_02_odBoxOk 2
      ⟨8146, 8185, 2048, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_1 :
    m9t12_02_odBoxOk 2
      ⟨8185, 8224, 2048, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_2 :
    m9t12_02_odBoxOk 2
      ⟨8224, 8263, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_3 :
    m9t12_02_odBoxOk 2
      ⟨8263, 8302, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_4 :
    m9t12_02_odBoxOk 2
      ⟨8302, 8341, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_5 :
    m9t12_02_odBoxOk 2
      ⟨8341, 8380, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_6 :
    m9t12_02_odBoxOk 2
      ⟨8380, 8419, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_7 :
    m9t12_02_odBoxOk 2
      ⟨8419, 8458, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_8 :
    m9t12_02_odBoxOk 2
      ⟨8458, 8497, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_9 :
    m9t12_02_odBoxOk 2
      ⟨8497, 8536, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_10 :
    m9t12_02_odBoxOk 2
      ⟨8536, 8575, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_11 :
    m9t12_02_odBoxOk 2
      ⟨8575, 8614, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_12 :
    m9t12_02_odBoxOk 2
      ⟨8614, 8653, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_13 :
    m9t12_02_odBoxOk 2
      ⟨8653, 8692, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_14 :
    m9t12_02_odBoxOk 2
      ⟨8692, 8731, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_15 :
    m9t12_02_odBoxOk 2
      ⟨8731, 8770, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_16 :
    m9t12_02_odBoxOk 2
      ⟨8770, 8809, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_17 :
    m9t12_02_odBoxOk 2
      ⟨8809, 8848, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_18 :
    m9t12_02_odBoxOk 2
      ⟨8848, 8887, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_19 :
    m9t12_02_odBoxOk 2
      ⟨8887, 8926, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_20 :
    m9t12_02_odBoxOk 2
      ⟨8926, 8965, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_21 :
    m9t12_02_odBoxOk 2
      ⟨8965, 9004, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_22 :
    m9t12_02_odBoxOk 2
      ⟨9004, 9043, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_23 :
    m9t12_02_odBoxOk 2
      ⟨9043, 9082, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_24 :
    m9t12_02_odBoxOk 2
      ⟨9082, 9121, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_25 :
    m9t12_02_odBoxOk 2
      ⟨9121, 9160, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_26 :
    m9t12_02_odBoxOk 2
      ⟨9160, 9199, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_27 :
    m9t12_02_odBoxOk 2
      ⟨9199, 9238, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_28 :
    m9t12_02_odBoxOk 2
      ⟨9238, 9277, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_29 :
    m9t12_02_odBoxOk 2
      ⟨9277, 9316, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_30 :
    m9t12_02_odBoxOk 2
      ⟨9316, 9355, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od2_g0_31 :
    m9t12_02_odBoxOk 2
      ⟨9355, 9394, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t12_02_od2_g0_boxes : List OddFastBox :=
  [⟨8146, 8185, 2048, 45, 12, 1, false⟩, ⟨8185, 8224, 2048, 45, 12, 1, false⟩,
   ⟨8224, 8263, 2048, 44, 13, 1, false⟩, ⟨8263, 8302, 2048, 44, 13, 1, false⟩,
   ⟨8302, 8341, 2048, 44, 13, 1, false⟩, ⟨8341, 8380, 2048, 44, 13, 1, false⟩,
   ⟨8380, 8419, 2048, 44, 13, 1, false⟩, ⟨8419, 8458, 2048, 44, 13, 1, false⟩,
   ⟨8458, 8497, 2048, 44, 13, 1, false⟩, ⟨8497, 8536, 2048, 44, 13, 1, false⟩,
   ⟨8536, 8575, 2048, 44, 13, 1, false⟩, ⟨8575, 8614, 2048, 44, 13, 1, false⟩,
   ⟨8614, 8653, 2048, 44, 13, 1, false⟩, ⟨8653, 8692, 2048, 44, 13, 1, false⟩,
   ⟨8692, 8731, 2048, 44, 13, 1, false⟩, ⟨8731, 8770, 2048, 44, 13, 1, false⟩,
   ⟨8770, 8809, 2048, 44, 13, 1, false⟩, ⟨8809, 8848, 2048, 44, 13, 1, false⟩,
   ⟨8848, 8887, 2048, 44, 13, 1, false⟩, ⟨8887, 8926, 2048, 44, 13, 1, false⟩,
   ⟨8926, 8965, 2048, 44, 13, 1, false⟩, ⟨8965, 9004, 2048, 44, 12, 1, false⟩,
   ⟨9004, 9043, 2048, 44, 12, 1, false⟩, ⟨9043, 9082, 2048, 44, 12, 1, false⟩,
   ⟨9082, 9121, 2048, 44, 12, 1, false⟩, ⟨9121, 9160, 2048, 44, 12, 1, false⟩,
   ⟨9160, 9199, 2048, 44, 12, 1, false⟩, ⟨9199, 9238, 2048, 44, 12, 1, false⟩,
   ⟨9238, 9277, 2048, 44, 12, 1, false⟩, ⟨9277, 9316, 2048, 44, 12, 1, false⟩,
   ⟨9316, 9355, 2048, 44, 12, 1, false⟩, ⟨9355, 9394, 2048, 44, 12, 1, false⟩]
private theorem m9t12_02_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t12_02_pPos m9t12_02_pNeg m9t12_02_pPosCol m9t12_02_pNegCol
      1030 1032 2814 2815 2000 2 48 1 9394 2048 8146 2048 m9t12_02_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od2_g0_31 <|
  checkOddSegFast_nil (by decide)

private theorem m9t12_02_od2_g0 :
    OnRect 1030 1032 2814 2815 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_02_alpha 48 1 2
        8146 2048 9394 2048) :=
  m9t12_02_gOddSeg 2 8146 2048 (by decide) 9394 2048 (by decide)
    m9t12_02_od2_g0_boxes rfl m9t12_02_od2_g0_ok

private theorem m9t12_02_od3_g0_0 :
    m9t12_02_odBoxOk 3
      ⟨4721, 4737, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od3_g0_1 :
    m9t12_02_odBoxOk 3
      ⟨4737, 4753, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od3_g0_2 :
    m9t12_02_odBoxOk 3
      ⟨4753, 4769, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od3_g0_3 :
    m9t12_02_odBoxOk 3
      ⟨4769, 4785, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od3_g0_4 :
    m9t12_02_odBoxOk 3
      ⟨4785, 4801, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od3_g0_5 :
    m9t12_02_odBoxOk 3
      ⟨4801, 4817, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od3_g0_6 :
    m9t12_02_odBoxOk 3
      ⟨4817, 4833, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od3_g0_7 :
    m9t12_02_odBoxOk 3
      ⟨4833, 4849, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t12_02_od3_g0_boxes : List OddFastBox :=
  [⟨4721, 4737, 1024, 44, 12, 1, false⟩, ⟨4737, 4753, 1024, 44, 12, 1, false⟩,
   ⟨4753, 4769, 1024, 44, 12, 1, false⟩, ⟨4769, 4785, 1024, 44, 12, 1, false⟩,
   ⟨4785, 4801, 1024, 44, 12, 1, false⟩, ⟨4801, 4817, 1024, 44, 12, 1, false⟩,
   ⟨4817, 4833, 1024, 44, 12, 1, false⟩, ⟨4833, 4849, 1024, 44, 12, 1, false⟩]
private theorem m9t12_02_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t12_02_pPos m9t12_02_pNeg m9t12_02_pPosCol m9t12_02_pNegCol
      1030 1032 2814 2815 2000 3 48 1 4849 1024 4721 1024 m9t12_02_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od3_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t12_02_od3_g0 :
    OnRect 1030 1032 2814 2815 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_02_alpha 48 1 3
        4721 1024 4849 1024) :=
  m9t12_02_gOddSeg 3 4721 1024 (by decide) 4849 1024 (by decide)
    m9t12_02_od3_g0_boxes rfl m9t12_02_od3_g0_ok

private theorem m9t12_02_od4_g0_0 :
    m9t12_02_odBoxOk 4
      ⟨6033, 6056, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od4_g0_1 :
    m9t12_02_odBoxOk 4
      ⟨6056, 6079, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od4_g0_2 :
    m9t12_02_odBoxOk 4
      ⟨6079, 6102, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od4_g0_3 :
    m9t12_02_odBoxOk 4
      ⟨6102, 6125, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od4_g0_4 :
    m9t12_02_odBoxOk 4
      ⟨6125, 6148, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od4_g0_5 :
    m9t12_02_odBoxOk 4
      ⟨6148, 6171, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od4_g0_6 :
    m9t12_02_odBoxOk 4
      ⟨6171, 6194, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od4_g0_7 :
    m9t12_02_odBoxOk 4
      ⟨6194, 6217, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od4_g0_8 :
    m9t12_02_odBoxOk 4
      ⟨6217, 6240, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od4_g0_9 :
    m9t12_02_odBoxOk 4
      ⟨6240, 6263, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od4_g0_10 :
    m9t12_02_odBoxOk 4
      ⟨6263, 6286, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od4_g0_11 :
    m9t12_02_odBoxOk 4
      ⟨6286, 6309, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od4_g0_12 :
    m9t12_02_odBoxOk 4
      ⟨6309, 6332, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od4_g0_13 :
    m9t12_02_odBoxOk 4
      ⟨6332, 6355, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od4_g0_14 :
    m9t12_02_odBoxOk 4
      ⟨6355, 6378, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od4_g0_15 :
    m9t12_02_odBoxOk 4
      ⟨6378, 6401, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m9t12_02_od4_g0_boxes : List OddFastBox :=
  [⟨6033, 6056, 1024, 43, 11, 1, false⟩, ⟨6056, 6079, 1024, 43, 11, 1, false⟩,
   ⟨6079, 6102, 1024, 43, 11, 1, false⟩, ⟨6102, 6125, 1024, 43, 11, 1, false⟩,
   ⟨6125, 6148, 1024, 43, 11, 1, false⟩, ⟨6148, 6171, 1024, 42, 11, 1, false⟩,
   ⟨6171, 6194, 1024, 42, 11, 1, false⟩, ⟨6194, 6217, 1024, 42, 11, 1, false⟩,
   ⟨6217, 6240, 1024, 42, 11, 1, false⟩, ⟨6240, 6263, 1024, 42, 11, 1, false⟩,
   ⟨6263, 6286, 1024, 42, 11, 1, false⟩, ⟨6286, 6309, 1024, 42, 11, 1, false⟩,
   ⟨6309, 6332, 1024, 42, 11, 1, false⟩, ⟨6332, 6355, 1024, 42, 11, 1, false⟩,
   ⟨6355, 6378, 1024, 42, 11, 1, false⟩, ⟨6378, 6401, 1024, 42, 11, 1, false⟩]
private theorem m9t12_02_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t12_02_pPos m9t12_02_pNeg m9t12_02_pPosCol m9t12_02_pNegCol
      1030 1032 2814 2815 2000 4 48 1 6401 1024 6033 1024 m9t12_02_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od4_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m9t12_02_od4_g0 :
    OnRect 1030 1032 2814 2815 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_02_alpha 48 1 4
        6033 1024 6401 1024) :=
  m9t12_02_gOddSeg 4 6033 1024 (by decide) 6401 1024 (by decide)
    m9t12_02_od4_g0_boxes rfl m9t12_02_od4_g0_ok

private theorem m9t12_02_od5_g0_0 :
    m9t12_02_odBoxOk 5
      ⟨858, 861, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od5_g0_1 :
    m9t12_02_odBoxOk 5
      ⟨861, 864, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od5_g0_2 :
    m9t12_02_odBoxOk 5
      ⟨864, 867, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od5_g0_3 :
    m9t12_02_odBoxOk 5
      ⟨867, 870, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t12_02_od5_g0_boxes : List OddFastBox :=
  [⟨858, 861, 128, 42, 12, 1, false⟩, ⟨861, 864, 128, 42, 12, 1, false⟩,
   ⟨864, 867, 128, 42, 12, 1, false⟩, ⟨867, 870, 128, 42, 12, 1, false⟩]
private theorem m9t12_02_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t12_02_pPos m9t12_02_pNeg m9t12_02_pPosCol m9t12_02_pNegCol
      1030 1032 2814 2815 2000 5 48 1 870 128 858 128 m9t12_02_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od5_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9t12_02_od5_g0 :
    OnRect 1030 1032 2814 2815 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_02_alpha 48 1 5
        858 128 870 128) :=
  m9t12_02_gOddSeg 5 858 128 (by decide) 870 128 (by decide)
    m9t12_02_od5_g0_boxes rfl m9t12_02_od5_g0_ok

private theorem m9t12_02_od6_g0_0 :
    m9t12_02_odBoxOk 6
      ⟨4185, 4195, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od6_g0_1 :
    m9t12_02_odBoxOk 6
      ⟨4195, 4205, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od6_g0_2 :
    m9t12_02_odBoxOk 6
      ⟨4205, 4215, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_02_od6_g0_3 :
    m9t12_02_odBoxOk 6
      ⟨4215, 4225, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private def m9t12_02_od6_g0_boxes : List OddFastBox :=
  [⟨4185, 4195, 512, 40, 11, 1, false⟩, ⟨4195, 4205, 512, 40, 11, 1, false⟩,
   ⟨4205, 4215, 512, 40, 11, 1, false⟩, ⟨4215, 4225, 512, 40, 11, 1, false⟩]
private theorem m9t12_02_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t12_02_pPos m9t12_02_pNeg m9t12_02_pPosCol m9t12_02_pNegCol
      1030 1032 2814 2815 2000 6 48 1 4225 512 4185 512 m9t12_02_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_02_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9t12_02_od6_g0 :
    OnRect 1030 1032 2814 2815 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_02_alpha 48 1 6
        4185 512 4225 512) :=
  m9t12_02_gOddSeg 6 4185 512 (by decide) 4225 512 (by decide)
    m9t12_02_od6_g0_boxes rfl m9t12_02_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
