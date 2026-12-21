/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A06bCore

/-!
# Tile-level gap boxes for `m7a_06b` (windows the parent `pcp098` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_06b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_06b_m11 m7a_06b_m12 m7a_06b_m22
      m7a_06b_m11Col m7a_06b_m12Col m7a_06b_m22Col
      m7a_06b_hsI m7a_06b_hσI m7a_06b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2465 2470 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_06b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_06b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_06b_m11 m7a_06b_m12 m7a_06b_m22
    m7a_06b_m11Col m7a_06b_m12Col m7a_06b_m22Col
    (by decide) (by decide) (by decide) m7a_06b_mat_ok
    m7a_06b_m11Col_ok m7a_06b_m12Col_ok m7a_06b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_06b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_06b_pPos m7a_06b_pNeg
      m7a_06b_pPosCol m7a_06b_pNegCol
      1024 1027 2465 2470 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2465 2470 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_06b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_06b_δ0I.Mem s35_scale
      (((2465 + 2470 - (1024 + 1027) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_06b_hδI.Mem s35_scale
      (((2470 - 2465 + (1027 - 1024) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_06b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_06b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_06b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_06b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_06b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_06b_psi_ok
    m7a_06b_pPosCol_ok m7a_06b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_06b_od2_g0_0 :
    m7a_06b_odBoxOk 2
      ⟨3389, 3420, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_1 :
    m7a_06b_odBoxOk 2
      ⟨3420, 3451, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_2 :
    m7a_06b_odBoxOk 2
      ⟨3451, 3482, 1024, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_3 :
    m7a_06b_odBoxOk 2
      ⟨6964, 6995, 2048, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_4 :
    m7a_06b_odBoxOk 2
      ⟨6995, 7026, 2048, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_5 :
    m7a_06b_odBoxOk 2
      ⟨7026, 7057, 2048, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_6 :
    m7a_06b_odBoxOk 2
      ⟨7057, 7088, 2048, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_7 :
    m7a_06b_odBoxOk 2
      ⟨7088, 7119, 2048, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_8 :
    m7a_06b_odBoxOk 2
      ⟨7119, 7150, 2048, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_9 :
    m7a_06b_odBoxOk 2
      ⟨7150, 7181, 2048, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_10 :
    m7a_06b_odBoxOk 2
      ⟨14362, 14393, 4096, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_11 :
    m7a_06b_odBoxOk 2
      ⟨14393, 14424, 4096, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_12 :
    m7a_06b_odBoxOk 2
      ⟨7212, 7243, 2048, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_13 :
    m7a_06b_odBoxOk 2
      ⟨7243, 7274, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_14 :
    m7a_06b_odBoxOk 2
      ⟨7274, 7305, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_15 :
    m7a_06b_odBoxOk 2
      ⟨7305, 7336, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_16 :
    m7a_06b_odBoxOk 2
      ⟨7336, 7367, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_17 :
    m7a_06b_odBoxOk 2
      ⟨7367, 7398, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_18 :
    m7a_06b_odBoxOk 2
      ⟨7398, 7429, 2048, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_19 :
    m7a_06b_odBoxOk 2
      ⟨7429, 7460, 2048, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_20 :
    m7a_06b_odBoxOk 2
      ⟨3730, 3761, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_21 :
    m7a_06b_odBoxOk 2
      ⟨3761, 3792, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_22 :
    m7a_06b_odBoxOk 2
      ⟨3792, 3823, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_23 :
    m7a_06b_odBoxOk 2
      ⟨3823, 3854, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od2_g0_24 :
    m7a_06b_odBoxOk 2
      ⟨3854, 3885, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private def m7a_06b_od2_g0_boxes : List OddFastBox :=
  [⟨3389, 3420, 1024, 45, 13, 1, true⟩, ⟨3420, 3451, 1024, 45, 14, 1, true⟩,
   ⟨3451, 3482, 1024, 45, 15, 4, true⟩, ⟨6964, 6995, 2048, 45, 14, 1, true⟩,
   ⟨6995, 7026, 2048, 45, 15, 1, true⟩, ⟨7026, 7057, 2048, 45, 15, 1, true⟩,
   ⟨7057, 7088, 2048, 45, 16, 1, true⟩, ⟨7088, 7119, 2048, 45, 17, 1, true⟩,
   ⟨7119, 7150, 2048, 45, 16, 1, true⟩, ⟨7150, 7181, 2048, 45, 15, 1, true⟩,
   ⟨14362, 14393, 4096, 51, 14, 1, false⟩, ⟨14393, 14424, 4096, 51, 13, 1, false⟩,
   ⟨7212, 7243, 2048, 45, 15, 1, false⟩, ⟨7243, 7274, 2048, 45, 14, 1, false⟩,
   ⟨7274, 7305, 2048, 45, 13, 1, false⟩, ⟨7305, 7336, 2048, 45, 13, 1, false⟩,
   ⟨7336, 7367, 2048, 45, 13, 1, false⟩, ⟨7367, 7398, 2048, 45, 13, 1, false⟩,
   ⟨7398, 7429, 2048, 45, 12, 1, false⟩, ⟨7429, 7460, 2048, 45, 12, 1, false⟩,
   ⟨3730, 3761, 1024, 45, 15, 1, false⟩, ⟨3761, 3792, 1024, 45, 13, 1, false⟩,
   ⟨3792, 3823, 1024, 45, 13, 1, false⟩, ⟨3823, 3854, 1024, 45, 12, 1, false⟩,
   ⟨3854, 3885, 1024, 45, 12, 1, false⟩]
private theorem m7a_06b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_06b_pPos m7a_06b_pNeg m7a_06b_pPosCol m7a_06b_pNegCol
      1024 1027 2465 2470 2000 2 48 1 3885 1024 3389 1024 m7a_06b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od2_g0_24 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_06b_od2_g0 :
    OnRect 1024 1027 2465 2470 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_06b_alpha 48 1 2
        3389 1024 3885 1024) :=
  m7a_06b_gOddSeg 2 3389 1024 (by decide) 3885 1024 (by decide)
    m7a_06b_od2_g0_boxes rfl m7a_06b_od2_g0_ok

private theorem m7a_06b_od3_g0_0 :
    m7a_06b_odBoxOk 3
      ⟨4434, 4463, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_1 :
    m7a_06b_odBoxOk 3
      ⟨4463, 4492, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_2 :
    m7a_06b_odBoxOk 3
      ⟨4492, 4521, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_3 :
    m7a_06b_odBoxOk 3
      ⟨4521, 4550, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_4 :
    m7a_06b_odBoxOk 3
      ⟨4550, 4579, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_5 :
    m7a_06b_odBoxOk 3
      ⟨4579, 4608, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_6 :
    m7a_06b_odBoxOk 3
      ⟨9216, 9245, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_7 :
    m7a_06b_odBoxOk 3
      ⟨9245, 9274, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_8 :
    m7a_06b_odBoxOk 3
      ⟨9274, 9303, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_9 :
    m7a_06b_odBoxOk 3
      ⟨9303, 9332, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_10 :
    m7a_06b_odBoxOk 3
      ⟨9332, 9361, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_11 :
    m7a_06b_odBoxOk 3
      ⟨9361, 9390, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_12 :
    m7a_06b_odBoxOk 3
      ⟨9390, 9419, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_13 :
    m7a_06b_odBoxOk 3
      ⟨9419, 9448, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_14 :
    m7a_06b_odBoxOk 3
      ⟨9448, 9477, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_15 :
    m7a_06b_odBoxOk 3
      ⟨9477, 9506, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_16 :
    m7a_06b_odBoxOk 3
      ⟨9506, 9535, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_17 :
    m7a_06b_odBoxOk 3
      ⟨9535, 9593, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_18 :
    m7a_06b_odBoxOk 3
      ⟨9593, 9651, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_19 :
    m7a_06b_odBoxOk 3
      ⟨9651, 9709, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_20 :
    m7a_06b_odBoxOk 3
      ⟨19418, 19505, 4096, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_06b_od3_g0_21 :
    m7a_06b_odBoxOk 3
      ⟨19505, 19592, 4096, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_06b_od3_g0_boxes : List OddFastBox :=
  [⟨4434, 4463, 1024, 44, 12, 1, true⟩, ⟨4463, 4492, 1024, 44, 13, 1, true⟩,
   ⟨4492, 4521, 1024, 44, 13, 1, true⟩, ⟨4521, 4550, 1024, 44, 14, 1, true⟩,
   ⟨4550, 4579, 1024, 44, 14, 1, true⟩, ⟨4579, 4608, 1024, 44, 14, 1, true⟩,
   ⟨9216, 9245, 2048, 44, 13, 1, false⟩, ⟨9245, 9274, 2048, 44, 13, 1, false⟩,
   ⟨9274, 9303, 2048, 44, 13, 1, false⟩, ⟨9303, 9332, 2048, 44, 13, 1, false⟩,
   ⟨9332, 9361, 2048, 44, 13, 1, false⟩, ⟨9361, 9390, 2048, 44, 13, 1, false⟩,
   ⟨9390, 9419, 2048, 44, 12, 1, false⟩, ⟨9419, 9448, 2048, 44, 12, 1, false⟩,
   ⟨9448, 9477, 2048, 44, 12, 1, false⟩, ⟨9477, 9506, 2048, 44, 12, 1, false⟩,
   ⟨9506, 9535, 2048, 44, 12, 1, false⟩, ⟨9535, 9593, 2048, 44, 14, 1, false⟩,
   ⟨9593, 9651, 2048, 44, 13, 1, false⟩, ⟨9651, 9709, 2048, 44, 12, 1, false⟩,
   ⟨19418, 19505, 4096, 44, 12, 1, false⟩, ⟨19505, 19592, 4096, 44, 11, 1, false⟩]
private theorem m7a_06b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_06b_pPos m7a_06b_pNeg m7a_06b_pPosCol m7a_06b_pNegCol
      1024 1027 2465 2470 2000 3 48 1 19592 4096 4434 1024 m7a_06b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_06b_od3_g0_21 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_06b_od3_g0 :
    OnRect 1024 1027 2465 2470 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_06b_alpha 48 1 3
        4434 1024 19592 4096) :=
  m7a_06b_gOddSeg 3 4434 1024 (by decide) 19592 4096 (by decide)
    m7a_06b_od3_g0_boxes rfl m7a_06b_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
