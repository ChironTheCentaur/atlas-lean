/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B20bCore

/-!
# Tile-level gap boxes for `m5b_20b` (windows the parent `pcp094` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m5b_20b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m5b_20b_m11 m5b_20b_m12 m5b_20b_m22
      m5b_20b_m11Col m5b_20b_m12Col m5b_20b_m22Col
      m5b_20b_hsI m5b_20b_hσI m5b_20b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1021 1024 2505 2510 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_20b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_20b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m5b_20b_m11 m5b_20b_m12 m5b_20b_m22
    m5b_20b_m11Col m5b_20b_m12Col m5b_20b_m22Col
    (by decide) (by decide) (by decide) m5b_20b_mat_ok
    m5b_20b_m11Col_ok m5b_20b_m12Col_ok m5b_20b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m5b_20b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m5b_20b_pPos m5b_20b_pNeg
      m5b_20b_pPosCol m5b_20b_pNegCol
      1021 1024 2505 2510 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1021 1024 2505 2510 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_20b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m5b_20b_δ0I.Mem s35_scale
      (((2505 + 2510 - (1021 + 1024) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m5b_20b_hδI.Mem s35_scale
      (((2510 - 2505 + (1024 - 1021) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_20b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_20b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m5b_20b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m5b_20b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_20b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m5b_20b_psi_ok
    m5b_20b_pPosCol_ok m5b_20b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m5b_20b_ev4_g0_0 :
    m5b_20b_evBoxOk 4
      ⟨1337, 1341, 256, 22, 8, 2⟩ = true := by
  decide +kernel
private theorem m5b_20b_ev4_g0_1 :
    m5b_20b_evBoxOk 4
      ⟨1341, 1343, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_20b_ev4_g0_2 :
    m5b_20b_evBoxOk 4
      ⟨1343, 1345, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_20b_ev4_g0_3 :
    m5b_20b_evBoxOk 4
      ⟨1345, 1347, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_20b_ev4_g0_4 :
    m5b_20b_evBoxOk 4
      ⟨1347, 1349, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_20b_ev4_g0_5 :
    m5b_20b_evBoxOk 4
      ⟨1349, 1351, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_20b_ev4_g0_6 :
    m5b_20b_evBoxOk 4
      ⟨1351, 1353, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private def m5b_20b_ev4_g0_boxes : List EvenFastBox :=
  [⟨1337, 1341, 256, 22, 8, 2⟩, ⟨1341, 1343, 256, 22, 7, 1⟩, ⟨1343, 1345, 256, 22, 7, 1⟩,
   ⟨1345, 1347, 256, 22, 7, 1⟩, ⟨1347, 1349, 256, 22, 7, 1⟩, ⟨1349, 1351, 256, 22, 6, 1⟩,
   ⟨1351, 1353, 256, 22, 6, 1⟩]
private theorem m5b_20b_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m5b_20b_m11 m5b_20b_m12 m5b_20b_m22
      m5b_20b_m11Col m5b_20b_m12Col m5b_20b_m22Col
      m5b_20b_hsI m5b_20b_hσI m5b_20b_heI
      4 48 1 1353 256 1337 256 m5b_20b_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m5b_20b_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_20b_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_20b_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_20b_ev4_g0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_20b_ev4_g0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_20b_ev4_g0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_20b_ev4_g0_6 <|
  checkEvenSegFast_nil (by decide)

private theorem m5b_20b_ev4_g0 :
    OnRect 1021 1024 2505 2510 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_20b_alpha 48 1 4
        1337 256 1353 256) :=
  m5b_20b_gEvenSeg 4 1337 256 (by decide) 1353 256 (by decide)
    m5b_20b_ev4_g0_boxes rfl m5b_20b_ev4_g0_ok

private theorem m5b_20b_od2_g0_0 :
    m5b_20b_odBoxOk 2
      ⟨3581, 3645, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_1 :
    m5b_20b_odBoxOk 2
      ⟨3645, 3677, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_2 :
    m5b_20b_odBoxOk 2
      ⟨3677, 3709, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_3 :
    m5b_20b_odBoxOk 2
      ⟨3709, 3741, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_4 :
    m5b_20b_odBoxOk 2
      ⟨3741, 3805, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_5 :
    m5b_20b_odBoxOk 2
      ⟨3805, 3869, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_6 :
    m5b_20b_odBoxOk 2
      ⟨3869, 3933, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_7 :
    m5b_20b_odBoxOk 2
      ⟨3933, 3997, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_8 :
    m5b_20b_odBoxOk 2
      ⟨3997, 4061, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_9 :
    m5b_20b_odBoxOk 2
      ⟨4061, 4093, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_10 :
    m5b_20b_odBoxOk 2
      ⟨4093, 4125, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_11 :
    m5b_20b_odBoxOk 2
      ⟨4125, 4157, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_12 :
    m5b_20b_odBoxOk 2
      ⟨4157, 4189, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_13 :
    m5b_20b_odBoxOk 2
      ⟨4189, 4221, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_14 :
    m5b_20b_odBoxOk 2
      ⟨4221, 4253, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_15 :
    m5b_20b_odBoxOk 2
      ⟨4253, 4285, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_16 :
    m5b_20b_odBoxOk 2
      ⟨4285, 4317, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_17 :
    m5b_20b_odBoxOk 2
      ⟨4317, 4349, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_18 :
    m5b_20b_odBoxOk 2
      ⟨4349, 4381, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_19 :
    m5b_20b_odBoxOk 2
      ⟨4381, 4413, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_20 :
    m5b_20b_odBoxOk 2
      ⟨4413, 4445, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_21 :
    m5b_20b_odBoxOk 2
      ⟨4445, 4477, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_22 :
    m5b_20b_odBoxOk 2
      ⟨4477, 4493, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_23 :
    m5b_20b_odBoxOk 2
      ⟨4493, 4509, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_24 :
    m5b_20b_odBoxOk 2
      ⟨4509, 4525, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_25 :
    m5b_20b_odBoxOk 2
      ⟨4525, 4541, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_26 :
    m5b_20b_odBoxOk 2
      ⟨4541, 4557, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_27 :
    m5b_20b_odBoxOk 2
      ⟨4557, 4573, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_28 :
    m5b_20b_odBoxOk 2
      ⟨4573, 4589, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_29 :
    m5b_20b_odBoxOk 2
      ⟨4589, 4605, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_30 :
    m5b_20b_odBoxOk 2
      ⟨4605, 4621, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_31 :
    m5b_20b_odBoxOk 2
      ⟨4621, 4637, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_32 :
    m5b_20b_odBoxOk 2
      ⟨4637, 4653, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_33 :
    m5b_20b_odBoxOk 2
      ⟨4653, 4669, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_34 :
    m5b_20b_odBoxOk 2
      ⟨4669, 4685, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_35 :
    m5b_20b_odBoxOk 2
      ⟨4685, 4701, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_36 :
    m5b_20b_odBoxOk 2
      ⟨4701, 4717, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_37 :
    m5b_20b_odBoxOk 2
      ⟨4717, 4733, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_38 :
    m5b_20b_odBoxOk 2
      ⟨4733, 4765, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_39 :
    m5b_20b_odBoxOk 2
      ⟨4765, 4797, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_40 :
    m5b_20b_odBoxOk 2
      ⟨4797, 4829, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_41 :
    m5b_20b_odBoxOk 2
      ⟨4829, 4861, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_42 :
    m5b_20b_odBoxOk 2
      ⟨4861, 4893, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_43 :
    m5b_20b_odBoxOk 2
      ⟨4893, 4925, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_44 :
    m5b_20b_odBoxOk 2
      ⟨4925, 4957, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_45 :
    m5b_20b_odBoxOk 2
      ⟨4957, 4989, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od2_g0_46 :
    m5b_20b_odBoxOk 2
      ⟨4989, 5037, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_20b_od2_g0_boxes : List OddFastBox :=
  [⟨3581, 3645, 1024, 45, 11, 1, true⟩, ⟨3645, 3677, 1024, 45, 10, 1, false⟩,
   ⟨3677, 3709, 1024, 45, 10, 1, false⟩, ⟨3709, 3741, 1024, 45, 10, 1, false⟩,
   ⟨3741, 3805, 1024, 45, 13, 1, false⟩, ⟨3805, 3869, 1024, 45, 12, 1, false⟩,
   ⟨3869, 3933, 1024, 45, 12, 1, false⟩, ⟨3933, 3997, 1024, 45, 12, 1, false⟩,
   ⟨3997, 4061, 1024, 45, 13, 1, false⟩, ⟨4061, 4093, 1024, 45, 10, 1, false⟩,
   ⟨4093, 4125, 1024, 45, 10, 1, false⟩, ⟨4125, 4157, 1024, 44, 10, 1, false⟩,
   ⟨4157, 4189, 1024, 44, 11, 1, false⟩, ⟨4189, 4221, 1024, 44, 11, 1, false⟩,
   ⟨4221, 4253, 1024, 44, 11, 1, false⟩, ⟨4253, 4285, 1024, 44, 11, 1, false⟩,
   ⟨4285, 4317, 1024, 44, 11, 1, false⟩, ⟨4317, 4349, 1024, 44, 11, 1, false⟩,
   ⟨4349, 4381, 1024, 44, 12, 1, false⟩, ⟨4381, 4413, 1024, 44, 12, 1, false⟩,
   ⟨4413, 4445, 1024, 44, 12, 1, false⟩, ⟨4445, 4477, 1024, 44, 13, 1, false⟩,
   ⟨4477, 4493, 1024, 44, 12, 1, false⟩, ⟨4493, 4509, 1024, 44, 12, 1, false⟩,
   ⟨4509, 4525, 1024, 44, 12, 1, false⟩, ⟨4525, 4541, 1024, 44, 13, 1, false⟩,
   ⟨4541, 4557, 1024, 44, 13, 1, false⟩, ⟨4557, 4573, 1024, 44, 13, 1, false⟩,
   ⟨4573, 4589, 1024, 44, 14, 1, false⟩, ⟨4589, 4605, 1024, 44, 14, 1, false⟩,
   ⟨4605, 4621, 1024, 44, 14, 1, false⟩, ⟨4621, 4637, 1024, 44, 14, 1, false⟩,
   ⟨4637, 4653, 1024, 44, 14, 1, false⟩, ⟨4653, 4669, 1024, 44, 13, 1, false⟩,
   ⟨4669, 4685, 1024, 44, 13, 1, false⟩, ⟨4685, 4701, 1024, 44, 12, 1, false⟩,
   ⟨4701, 4717, 1024, 44, 12, 1, false⟩, ⟨4717, 4733, 1024, 44, 12, 1, false⟩,
   ⟨4733, 4765, 1024, 44, 14, 1, false⟩, ⟨4765, 4797, 1024, 44, 12, 1, false⟩,
   ⟨4797, 4829, 1024, 44, 12, 1, false⟩, ⟨4829, 4861, 1024, 44, 11, 1, false⟩,
   ⟨4861, 4893, 1024, 44, 11, 1, false⟩, ⟨4893, 4925, 1024, 44, 11, 1, false⟩,
   ⟨4925, 4957, 1024, 44, 10, 1, false⟩, ⟨4957, 4989, 1024, 44, 10, 1, false⟩,
   ⟨4989, 5037, 1024, 44, 10, 1, false⟩]
private theorem m5b_20b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_20b_pPos m5b_20b_pNeg m5b_20b_pPosCol m5b_20b_pNegCol
      1021 1024 2505 2510 2000 2 48 1 5037 1024 3581 1024 m5b_20b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od2_g0_46 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_20b_od2_g0 :
    OnRect 1021 1024 2505 2510 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_20b_alpha 48 1 2
        3581 1024 5037 1024) :=
  m5b_20b_gOddSeg 2 3581 1024 (by decide) 5037 1024 (by decide)
    m5b_20b_od2_g0_boxes rfl m5b_20b_od2_g0_ok

private theorem m5b_20b_od3_g0_0 :
    m5b_20b_odBoxOk 3
      ⟨4165, 4197, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_1 :
    m5b_20b_odBoxOk 3
      ⟨4197, 4229, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_2 :
    m5b_20b_odBoxOk 3
      ⟨4229, 4261, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_3 :
    m5b_20b_odBoxOk 3
      ⟨4261, 4293, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_4 :
    m5b_20b_odBoxOk 3
      ⟨4293, 4325, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_5 :
    m5b_20b_odBoxOk 3
      ⟨4325, 4357, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_6 :
    m5b_20b_odBoxOk 3
      ⟨4357, 4389, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_7 :
    m5b_20b_odBoxOk 3
      ⟨4389, 4421, 1024, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_8 :
    m5b_20b_odBoxOk 3
      ⟨4421, 4437, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_9 :
    m5b_20b_odBoxOk 3
      ⟨4437, 4453, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_10 :
    m5b_20b_odBoxOk 3
      ⟨4453, 4469, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_11 :
    m5b_20b_odBoxOk 3
      ⟨4469, 4485, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_12 :
    m5b_20b_odBoxOk 3
      ⟨4485, 4501, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_13 :
    m5b_20b_odBoxOk 3
      ⟨4501, 4517, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_14 :
    m5b_20b_odBoxOk 3
      ⟨4517, 4533, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_15 :
    m5b_20b_odBoxOk 3
      ⟨4533, 4549, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_16 :
    m5b_20b_odBoxOk 3
      ⟨4549, 4565, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_17 :
    m5b_20b_odBoxOk 3
      ⟨4565, 4581, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_18 :
    m5b_20b_odBoxOk 3
      ⟨4581, 4597, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_19 :
    m5b_20b_odBoxOk 3
      ⟨4597, 4613, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_20 :
    m5b_20b_odBoxOk 3
      ⟨4613, 4629, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_21 :
    m5b_20b_odBoxOk 3
      ⟨4629, 4645, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_22 :
    m5b_20b_odBoxOk 3
      ⟨4645, 4661, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_23 :
    m5b_20b_odBoxOk 3
      ⟨4661, 4677, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_24 :
    m5b_20b_odBoxOk 3
      ⟨4677, 4693, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_25 :
    m5b_20b_odBoxOk 3
      ⟨4693, 4725, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_26 :
    m5b_20b_odBoxOk 3
      ⟨4725, 4757, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_27 :
    m5b_20b_odBoxOk 3
      ⟨4757, 4789, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_28 :
    m5b_20b_odBoxOk 3
      ⟨4789, 4821, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_29 :
    m5b_20b_odBoxOk 3
      ⟨4821, 4853, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_30 :
    m5b_20b_odBoxOk 3
      ⟨4853, 4885, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od3_g0_31 :
    m5b_20b_odBoxOk 3
      ⟨4885, 4917, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_20b_od3_g0_boxes : List OddFastBox :=
  [⟨4165, 4197, 1024, 44, 11, 1, true⟩, ⟨4197, 4229, 1024, 44, 11, 1, true⟩,
   ⟨4229, 4261, 1024, 44, 12, 1, true⟩, ⟨4261, 4293, 1024, 44, 12, 1, true⟩,
   ⟨4293, 4325, 1024, 44, 12, 1, true⟩, ⟨4325, 4357, 1024, 44, 13, 1, true⟩,
   ⟨4357, 4389, 1024, 44, 14, 1, true⟩, ⟨4389, 4421, 1024, 44, 15, 4, true⟩,
   ⟨4421, 4437, 1024, 44, 13, 1, true⟩, ⟨4437, 4453, 1024, 44, 13, 1, true⟩,
   ⟨4453, 4469, 1024, 44, 13, 1, true⟩, ⟨4469, 4485, 1024, 44, 14, 1, true⟩,
   ⟨4485, 4501, 1024, 44, 15, 1, true⟩, ⟨4501, 4517, 1024, 44, 15, 1, true⟩,
   ⟨4517, 4533, 1024, 44, 15, 1, true⟩, ⟨4533, 4549, 1024, 44, 15, 1, true⟩,
   ⟨4549, 4565, 1024, 44, 14, 1, true⟩, ⟨4565, 4581, 1024, 44, 14, 1, true⟩,
   ⟨4581, 4597, 1024, 44, 13, 1, true⟩, ⟨4597, 4613, 1024, 44, 13, 1, true⟩,
   ⟨4613, 4629, 1024, 44, 13, 1, false⟩, ⟨4629, 4645, 1024, 44, 12, 1, false⟩,
   ⟨4645, 4661, 1024, 44, 12, 1, false⟩, ⟨4661, 4677, 1024, 44, 12, 1, false⟩,
   ⟨4677, 4693, 1024, 44, 11, 1, false⟩, ⟨4693, 4725, 1024, 44, 14, 1, false⟩,
   ⟨4725, 4757, 1024, 44, 12, 1, false⟩, ⟨4757, 4789, 1024, 44, 11, 1, false⟩,
   ⟨4789, 4821, 1024, 44, 11, 1, false⟩, ⟨4821, 4853, 1024, 44, 11, 1, false⟩,
   ⟨4853, 4885, 1024, 44, 10, 1, false⟩, ⟨4885, 4917, 1024, 44, 10, 1, false⟩]
private theorem m5b_20b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_20b_pPos m5b_20b_pNeg m5b_20b_pPosCol m5b_20b_pNegCol
      1021 1024 2505 2510 2000 3 48 1 4917 1024 4165 1024 m5b_20b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od3_g0_31 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_20b_od3_g0 :
    OnRect 1021 1024 2505 2510 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_20b_alpha 48 1 3
        4165 1024 4917 1024) :=
  m5b_20b_gOddSeg 3 4165 1024 (by decide) 4917 1024 (by decide)
    m5b_20b_od3_g0_boxes rfl m5b_20b_od3_g0_ok

private theorem m5b_20b_od4_g0_0 :
    m5b_20b_odBoxOk 4
      ⟨1515, 1523, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od4_g0_1 :
    m5b_20b_odBoxOk 4
      ⟨1523, 1531, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od4_g0_2 :
    m5b_20b_odBoxOk 4
      ⟨1531, 1535, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od4_g0_3 :
    m5b_20b_odBoxOk 4
      ⟨1535, 1539, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od4_g0_4 :
    m5b_20b_odBoxOk 4
      ⟨1539, 1543, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od4_g0_5 :
    m5b_20b_odBoxOk 4
      ⟨1543, 1547, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od4_g0_6 :
    m5b_20b_odBoxOk 4
      ⟨1547, 1551, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od4_g0_7 :
    m5b_20b_odBoxOk 4
      ⟨1551, 1555, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od4_g0_8 :
    m5b_20b_odBoxOk 4
      ⟨1555, 1559, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od4_g0_9 :
    m5b_20b_odBoxOk 4
      ⟨1559, 1563, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od4_g0_10 :
    m5b_20b_odBoxOk 4
      ⟨1563, 1571, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od4_g0_11 :
    m5b_20b_odBoxOk 4
      ⟨1571, 1579, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m5b_20b_od4_g0_boxes : List OddFastBox :=
  [⟨1515, 1523, 256, 43, 11, 1, false⟩, ⟨1523, 1531, 256, 43, 12, 1, false⟩,
   ⟨1531, 1535, 256, 43, 11, 1, false⟩, ⟨1535, 1539, 256, 43, 12, 1, false⟩,
   ⟨1539, 1543, 256, 42, 12, 1, false⟩, ⟨1543, 1547, 256, 42, 12, 1, false⟩,
   ⟨1547, 1551, 256, 42, 12, 1, false⟩, ⟨1551, 1555, 256, 42, 12, 1, false⟩,
   ⟨1555, 1559, 256, 42, 12, 1, false⟩, ⟨1559, 1563, 256, 42, 11, 1, false⟩,
   ⟨1563, 1571, 256, 42, 12, 1, false⟩, ⟨1571, 1579, 256, 42, 11, 1, false⟩]
private theorem m5b_20b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_20b_pPos m5b_20b_pNeg m5b_20b_pPosCol m5b_20b_pNegCol
      1021 1024 2505 2510 2000 4 48 1 1579 256 1515 256 m5b_20b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od4_g0_11 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_20b_od4_g0 :
    OnRect 1021 1024 2505 2510 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_20b_alpha 48 1 4
        1515 256 1579 256) :=
  m5b_20b_gOddSeg 4 1515 256 (by decide) 1579 256 (by decide)
    m5b_20b_od4_g0_boxes rfl m5b_20b_od4_g0_ok

private theorem m5b_20b_od5_g0_0 :
    m5b_20b_odBoxOk 5
      ⟨6642, 6669, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20b_od5_g0_1 :
    m5b_20b_odBoxOk 5
      ⟨6669, 6696, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od5_g0_2 :
    m5b_20b_odBoxOk 5
      ⟨6696, 6723, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od5_g0_3 :
    m5b_20b_odBoxOk 5
      ⟨6723, 6750, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od5_g0_4 :
    m5b_20b_odBoxOk 5
      ⟨6750, 6777, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od5_g0_5 :
    m5b_20b_odBoxOk 5
      ⟨6777, 6804, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od5_g0_6 :
    m5b_20b_odBoxOk 5
      ⟨6804, 6831, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od5_g0_7 :
    m5b_20b_odBoxOk 5
      ⟨6831, 6858, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od5_g0_8 :
    m5b_20b_odBoxOk 5
      ⟨6858, 6885, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od5_g0_9 :
    m5b_20b_odBoxOk 5
      ⟨6885, 6912, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od5_g0_10 :
    m5b_20b_odBoxOk 5
      ⟨6912, 6939, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od5_g0_11 :
    m5b_20b_odBoxOk 5
      ⟨6939, 6966, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od5_g0_12 :
    m5b_20b_odBoxOk 5
      ⟨6966, 6993, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od5_g0_13 :
    m5b_20b_odBoxOk 5
      ⟨6993, 7020, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od5_g0_14 :
    m5b_20b_odBoxOk 5
      ⟨7020, 7047, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od5_g0_15 :
    m5b_20b_odBoxOk 5
      ⟨7047, 7074, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_20b_od5_g0_boxes : List OddFastBox :=
  [⟨6642, 6669, 1024, 42, 11, 1, true⟩, ⟨6669, 6696, 1024, 42, 11, 1, false⟩,
   ⟨6696, 6723, 1024, 42, 12, 1, false⟩, ⟨6723, 6750, 1024, 42, 12, 1, false⟩,
   ⟨6750, 6777, 1024, 42, 12, 1, false⟩, ⟨6777, 6804, 1024, 42, 12, 1, false⟩,
   ⟨6804, 6831, 1024, 42, 12, 1, false⟩, ⟨6831, 6858, 1024, 42, 12, 1, false⟩,
   ⟨6858, 6885, 1024, 42, 12, 1, false⟩, ⟨6885, 6912, 1024, 42, 12, 1, false⟩,
   ⟨6912, 6939, 1024, 42, 11, 1, false⟩, ⟨6939, 6966, 1024, 42, 11, 1, false⟩,
   ⟨6966, 6993, 1024, 42, 11, 1, false⟩, ⟨6993, 7020, 1024, 42, 11, 1, false⟩,
   ⟨7020, 7047, 1024, 42, 11, 1, false⟩, ⟨7047, 7074, 1024, 42, 10, 1, false⟩]
private theorem m5b_20b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_20b_pPos m5b_20b_pNeg m5b_20b_pPosCol m5b_20b_pNegCol
      1021 1024 2505 2510 2000 5 48 1 7074 1024 6642 1024 m5b_20b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od5_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_20b_od5_g0 :
    OnRect 1021 1024 2505 2510 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_20b_alpha 48 1 5
        6642 1024 7074 1024) :=
  m5b_20b_gOddSeg 5 6642 1024 (by decide) 7074 1024 (by decide)
    m5b_20b_od5_g0_boxes rfl m5b_20b_od5_g0_ok

private theorem m5b_20b_od8_g0_0 :
    m5b_20b_odBoxOk 8
      ⟨10353, 10369, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od8_g0_1 :
    m5b_20b_odBoxOk 8
      ⟨10369, 10385, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20b_od8_g0_2 :
    m5b_20b_odBoxOk 8
      ⟨10385, 10417, 1024, 38, 14, 1, false⟩ = true := by
  decide +kernel
private def m5b_20b_od8_g0_boxes : List OddFastBox :=
  [⟨10353, 10369, 1024, 38, 10, 1, false⟩, ⟨10369, 10385, 1024, 38, 10, 1, false⟩,
   ⟨10385, 10417, 1024, 38, 14, 1, false⟩]
private theorem m5b_20b_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_20b_pPos m5b_20b_pNeg m5b_20b_pPosCol m5b_20b_pNegCol
      1021 1024 2505 2510 2000 8 48 1 10417 1024 10353 1024 m5b_20b_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_20b_od8_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_20b_od8_g0 :
    OnRect 1021 1024 2505 2510 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_20b_alpha 48 1 8
        10353 1024 10417 1024) :=
  m5b_20b_gOddSeg 8 10353 1024 (by decide) 10417 1024 (by decide)
    m5b_20b_od8_g0_boxes rfl m5b_20b_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
