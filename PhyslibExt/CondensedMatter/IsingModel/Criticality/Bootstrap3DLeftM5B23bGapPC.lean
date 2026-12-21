/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B23bCore

/-!
# Tile-level gap boxes for `m5b_23b` (windows the parent `pcp117` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m5b_23b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m5b_23b_m11 m5b_23b_m12 m5b_23b_m22
      m5b_23b_m11Col m5b_23b_m12Col m5b_23b_m22Col
      m5b_23b_hsI m5b_23b_hσI m5b_23b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1021 1024 2535 2540 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_23b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_23b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m5b_23b_m11 m5b_23b_m12 m5b_23b_m22
    m5b_23b_m11Col m5b_23b_m12Col m5b_23b_m22Col
    (by decide) (by decide) (by decide) m5b_23b_mat_ok
    m5b_23b_m11Col_ok m5b_23b_m12Col_ok m5b_23b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m5b_23b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m5b_23b_pPos m5b_23b_pNeg
      m5b_23b_pPosCol m5b_23b_pNegCol
      1021 1024 2535 2540 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1021 1024 2535 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_23b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m5b_23b_δ0I.Mem s35_scale
      (((2535 + 2540 - (1021 + 1024) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m5b_23b_hδI.Mem s35_scale
      (((2540 - 2535 + (1024 - 1021) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_23b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_23b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m5b_23b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m5b_23b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_23b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m5b_23b_psi_ok
    m5b_23b_pPosCol_ok m5b_23b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m5b_23b_od2_g0_0 :
    m5b_23b_odBoxOk 2
      ⟨4399, 4422, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od2_g0_1 :
    m5b_23b_odBoxOk 2
      ⟨4422, 4445, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od2_g0_2 :
    m5b_23b_odBoxOk 2
      ⟨4445, 4468, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od2_g0_3 :
    m5b_23b_odBoxOk 2
      ⟨4468, 4491, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od2_g0_4 :
    m5b_23b_odBoxOk 2
      ⟨4491, 4514, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od2_g0_5 :
    m5b_23b_odBoxOk 2
      ⟨4514, 4537, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od2_g0_6 :
    m5b_23b_odBoxOk 2
      ⟨4537, 4560, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od2_g0_7 :
    m5b_23b_odBoxOk 2
      ⟨4560, 4583, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od2_g0_8 :
    m5b_23b_odBoxOk 2
      ⟨4583, 4606, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od2_g0_9 :
    m5b_23b_odBoxOk 2
      ⟨4606, 4629, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od2_g0_10 :
    m5b_23b_odBoxOk 2
      ⟨4629, 4652, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od2_g0_11 :
    m5b_23b_odBoxOk 2
      ⟨4652, 4675, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od2_g0_12 :
    m5b_23b_odBoxOk 2
      ⟨4675, 4698, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od2_g0_13 :
    m5b_23b_odBoxOk 2
      ⟨4698, 4721, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od2_g0_14 :
    m5b_23b_odBoxOk 2
      ⟨4721, 4744, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od2_g0_15 :
    m5b_23b_odBoxOk 2
      ⟨4744, 4767, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m5b_23b_od2_g0_boxes : List OddFastBox :=
  [⟨4399, 4422, 1024, 44, 12, 1, false⟩, ⟨4422, 4445, 1024, 44, 12, 1, false⟩,
   ⟨4445, 4468, 1024, 44, 12, 1, false⟩, ⟨4468, 4491, 1024, 44, 12, 1, false⟩,
   ⟨4491, 4514, 1024, 44, 13, 1, false⟩, ⟨4514, 4537, 1024, 44, 13, 1, false⟩,
   ⟨4537, 4560, 1024, 44, 13, 1, false⟩, ⟨4560, 4583, 1024, 44, 13, 1, false⟩,
   ⟨4583, 4606, 1024, 44, 13, 1, false⟩, ⟨4606, 4629, 1024, 44, 13, 1, false⟩,
   ⟨4629, 4652, 1024, 44, 13, 1, false⟩, ⟨4652, 4675, 1024, 44, 13, 1, false⟩,
   ⟨4675, 4698, 1024, 44, 12, 1, false⟩, ⟨4698, 4721, 1024, 44, 12, 1, false⟩,
   ⟨4721, 4744, 1024, 44, 12, 1, false⟩, ⟨4744, 4767, 1024, 44, 11, 1, false⟩]
private theorem m5b_23b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_23b_pPos m5b_23b_pNeg m5b_23b_pPosCol m5b_23b_pNegCol
      1021 1024 2535 2540 2000 2 48 1 4767 1024 4399 1024 m5b_23b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od2_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_23b_od2_g0 :
    OnRect 1021 1024 2535 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_23b_alpha 48 1 2
        4399 1024 4767 1024) :=
  m5b_23b_gOddSeg 2 4399 1024 (by decide) 4767 1024 (by decide)
    m5b_23b_od2_g0_boxes rfl m5b_23b_od2_g0_ok

private theorem m5b_23b_od3_g0_0 :
    m5b_23b_odBoxOk 3
      ⟨1114, 1121, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23b_od3_g0_1 :
    m5b_23b_odBoxOk 3
      ⟨1121, 1128, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23b_od3_g0_2 :
    m5b_23b_odBoxOk 3
      ⟨1128, 1135, 256, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23b_od3_g0_3 :
    m5b_23b_odBoxOk 3
      ⟨1135, 1142, 256, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23b_od3_g0_4 :
    m5b_23b_odBoxOk 3
      ⟨1142, 1149, 256, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23b_od3_g0_5 :
    m5b_23b_odBoxOk 3
      ⟨1149, 1156, 256, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23b_od3_g0_6 :
    m5b_23b_odBoxOk 3
      ⟨2312, 2319, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od3_g0_7 :
    m5b_23b_odBoxOk 3
      ⟨2319, 2326, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od3_g0_8 :
    m5b_23b_odBoxOk 3
      ⟨2326, 2333, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od3_g0_9 :
    m5b_23b_odBoxOk 3
      ⟨2333, 2340, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m5b_23b_od3_g0_boxes : List OddFastBox :=
  [⟨1114, 1121, 256, 44, 13, 1, true⟩, ⟨1121, 1128, 256, 44, 14, 1, true⟩,
   ⟨1128, 1135, 256, 44, 15, 1, true⟩, ⟨1135, 1142, 256, 44, 15, 1, true⟩,
   ⟨1142, 1149, 256, 44, 17, 1, true⟩, ⟨1149, 1156, 256, 44, 15, 1, true⟩,
   ⟨2312, 2319, 512, 44, 12, 1, false⟩, ⟨2319, 2326, 512, 44, 12, 1, false⟩,
   ⟨2326, 2333, 512, 44, 12, 1, false⟩, ⟨2333, 2340, 512, 44, 12, 1, false⟩]
private theorem m5b_23b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_23b_pPos m5b_23b_pNeg m5b_23b_pPosCol m5b_23b_pNegCol
      1021 1024 2535 2540 2000 3 48 1 2340 512 1114 256 m5b_23b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od3_g0_9 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_23b_od3_g0 :
    OnRect 1021 1024 2535 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_23b_alpha 48 1 3
        1114 256 2340 512) :=
  m5b_23b_gOddSeg 3 1114 256 (by decide) 2340 512 (by decide)
    m5b_23b_od3_g0_boxes rfl m5b_23b_od3_g0_ok

private theorem m5b_23b_od4_g0_0 :
    m5b_23b_odBoxOk 4
      ⟨3081, 3089, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od4_g0_1 :
    m5b_23b_odBoxOk 4
      ⟨3089, 3097, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od4_g0_2 :
    m5b_23b_odBoxOk 4
      ⟨3097, 3105, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23b_od4_g0_3 :
    m5b_23b_odBoxOk 4
      ⟨3105, 3113, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m5b_23b_od4_g0_boxes : List OddFastBox :=
  [⟨3081, 3089, 512, 42, 12, 1, false⟩, ⟨3089, 3097, 512, 42, 12, 1, false⟩,
   ⟨3097, 3105, 512, 42, 12, 1, false⟩, ⟨3105, 3113, 512, 42, 12, 1, false⟩]
private theorem m5b_23b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_23b_pPos m5b_23b_pNeg m5b_23b_pPosCol m5b_23b_pNegCol
      1021 1024 2535 2540 2000 4 48 1 3113 512 3081 512 m5b_23b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_23b_od4_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_23b_od4_g0 :
    OnRect 1021 1024 2535 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_23b_alpha 48 1 4
        3081 512 3113 512) :=
  m5b_23b_gOddSeg 4 3081 512 (by decide) 3113 512 (by decide)
    m5b_23b_od4_g0_boxes rfl m5b_23b_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
