/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba00aCore

/-!
# Tile-level gap boxes for `m7ba_00a` (windows the parent `pcp100` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7ba_00a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7ba_00a_m11 m7ba_00a_m12 m7ba_00a_m22
      m7ba_00a_m11Col m7ba_00a_m12Col m7ba_00a_m22Col
      m7ba_00a_hsI m7ba_00a_hσI m7ba_00a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2580 2585 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7ba_00a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7ba_00a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7ba_00a_m11 m7ba_00a_m12 m7ba_00a_m22
    m7ba_00a_m11Col m7ba_00a_m12Col m7ba_00a_m22Col
    (by decide) (by decide) (by decide) m7ba_00a_mat_ok
    m7ba_00a_m11Col_ok m7ba_00a_m12Col_ok m7ba_00a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7ba_00a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7ba_00a_pPos m7ba_00a_pNeg
      m7ba_00a_pPosCol m7ba_00a_pNegCol
      1024 1027 2580 2585 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2580 2585 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_00a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7ba_00a_δ0I.Mem s35_scale
      (((2580 + 2585 - (1024 + 1027) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7ba_00a_hδI.Mem s35_scale
      (((2585 - 2580 + (1027 - 1024) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7ba_00a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7ba_00a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7ba_00a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7ba_00a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7ba_00a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7ba_00a_psi_ok
    m7ba_00a_pPosCol_ok m7ba_00a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7ba_00a_ev4_g0_0 :
    m7ba_00a_evBoxOk 4
      ⟨1367, 1369, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_00a_ev4_g0_1 :
    m7ba_00a_evBoxOk 4
      ⟨1369, 1371, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_00a_ev4_g0_2 :
    m7ba_00a_evBoxOk 4
      ⟨1371, 1373, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_00a_ev4_g0_3 :
    m7ba_00a_evBoxOk 4
      ⟨1373, 1375, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_00a_ev4_g0_4 :
    m7ba_00a_evBoxOk 4
      ⟨1375, 1377, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_00a_ev4_g0_5 :
    m7ba_00a_evBoxOk 4
      ⟨1377, 1379, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_00a_ev4_g0_6 :
    m7ba_00a_evBoxOk 4
      ⟨1379, 1381, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_00a_ev4_g0_7 :
    m7ba_00a_evBoxOk 4
      ⟨1381, 1383, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private def m7ba_00a_ev4_g0_boxes : List EvenFastBox :=
  [⟨1367, 1369, 256, 22, 6, 1⟩, ⟨1369, 1371, 256, 22, 6, 1⟩, ⟨1371, 1373, 256, 22, 6, 1⟩,
   ⟨1373, 1375, 256, 22, 6, 1⟩, ⟨1375, 1377, 256, 22, 6, 1⟩, ⟨1377, 1379, 256, 22, 6, 1⟩,
   ⟨1379, 1381, 256, 22, 6, 1⟩, ⟨1381, 1383, 256, 22, 6, 1⟩]
private theorem m7ba_00a_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7ba_00a_m11 m7ba_00a_m12 m7ba_00a_m22
      m7ba_00a_m11Col m7ba_00a_m12Col m7ba_00a_m22Col
      m7ba_00a_hsI m7ba_00a_hσI m7ba_00a_heI
      4 48 1 1383 256 1367 256 m7ba_00a_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7ba_00a_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_00a_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_00a_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_00a_ev4_g0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_00a_ev4_g0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_00a_ev4_g0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_00a_ev4_g0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_00a_ev4_g0_7 <|
  checkEvenSegFast_nil (by decide)

private theorem m7ba_00a_ev4_g0 :
    OnRect 1024 1027 2580 2585 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7ba_00a_alpha 48 1 4
        1367 256 1383 256) :=
  m7ba_00a_gEvenSeg 4 1367 256 (by decide) 1383 256 (by decide)
    m7ba_00a_ev4_g0_boxes rfl m7ba_00a_ev4_g0_ok

private theorem m7ba_00a_od2_g0_0 :
    m7ba_00a_odBoxOk 2
      ⟨3357, 3421, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_1 :
    m7ba_00a_odBoxOk 2
      ⟨3421, 3485, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_2 :
    m7ba_00a_odBoxOk 2
      ⟨3485, 3549, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_3 :
    m7ba_00a_odBoxOk 2
      ⟨3549, 3613, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_4 :
    m7ba_00a_odBoxOk 2
      ⟨3613, 3645, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_5 :
    m7ba_00a_odBoxOk 2
      ⟨3645, 3677, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_6 :
    m7ba_00a_odBoxOk 2
      ⟨3677, 3741, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_7 :
    m7ba_00a_odBoxOk 2
      ⟨3741, 3805, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_8 :
    m7ba_00a_odBoxOk 2
      ⟨3805, 3869, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_9 :
    m7ba_00a_odBoxOk 2
      ⟨3869, 3933, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_10 :
    m7ba_00a_odBoxOk 2
      ⟨3933, 3997, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_11 :
    m7ba_00a_odBoxOk 2
      ⟨3997, 4061, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_12 :
    m7ba_00a_odBoxOk 2
      ⟨4061, 4125, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_13 :
    m7ba_00a_odBoxOk 2
      ⟨4125, 4189, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_14 :
    m7ba_00a_odBoxOk 2
      ⟨4189, 4221, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_15 :
    m7ba_00a_odBoxOk 2
      ⟨4221, 4253, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_16 :
    m7ba_00a_odBoxOk 2
      ⟨4253, 4285, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_17 :
    m7ba_00a_odBoxOk 2
      ⟨4285, 4317, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_18 :
    m7ba_00a_odBoxOk 2
      ⟨4317, 4349, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_19 :
    m7ba_00a_odBoxOk 2
      ⟨4349, 4381, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_20 :
    m7ba_00a_odBoxOk 2
      ⟨4381, 4413, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_21 :
    m7ba_00a_odBoxOk 2
      ⟨4413, 4445, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_22 :
    m7ba_00a_odBoxOk 2
      ⟨4445, 4477, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_23 :
    m7ba_00a_odBoxOk 2
      ⟨4477, 4509, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_24 :
    m7ba_00a_odBoxOk 2
      ⟨4509, 4541, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_25 :
    m7ba_00a_odBoxOk 2
      ⟨4541, 4573, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_26 :
    m7ba_00a_odBoxOk 2
      ⟨4573, 4605, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_27 :
    m7ba_00a_odBoxOk 2
      ⟨4605, 4637, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_28 :
    m7ba_00a_odBoxOk 2
      ⟨4637, 4669, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_29 :
    m7ba_00a_odBoxOk 2
      ⟨4669, 4701, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_30 :
    m7ba_00a_odBoxOk 2
      ⟨4701, 4733, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_31 :
    m7ba_00a_odBoxOk 2
      ⟨4733, 4765, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_32 :
    m7ba_00a_odBoxOk 2
      ⟨4765, 4797, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_33 :
    m7ba_00a_odBoxOk 2
      ⟨4797, 4829, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_34 :
    m7ba_00a_odBoxOk 2
      ⟨4829, 4861, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_35 :
    m7ba_00a_odBoxOk 2
      ⟨4861, 4893, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_36 :
    m7ba_00a_odBoxOk 2
      ⟨4893, 4925, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_37 :
    m7ba_00a_odBoxOk 2
      ⟨4925, 4957, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_38 :
    m7ba_00a_odBoxOk 2
      ⟨4957, 4989, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_39 :
    m7ba_00a_odBoxOk 2
      ⟨4989, 5021, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_40 :
    m7ba_00a_odBoxOk 2
      ⟨5021, 5053, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_41 :
    m7ba_00a_odBoxOk 2
      ⟨5053, 5117, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_42 :
    m7ba_00a_odBoxOk 2
      ⟨5117, 5157, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od2_g0_43 :
    m7ba_00a_odBoxOk 2
      ⟨5157, 5197, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private def m7ba_00a_od2_g0_boxes : List OddFastBox :=
  [⟨3357, 3421, 1024, 45, 11, 1, true⟩, ⟨3421, 3485, 1024, 45, 11, 1, true⟩,
   ⟨3485, 3549, 1024, 45, 11, 1, true⟩, ⟨3549, 3613, 1024, 45, 11, 1, true⟩,
   ⟨3613, 3645, 1024, 45, 10, 1, false⟩, ⟨3645, 3677, 1024, 45, 10, 1, false⟩,
   ⟨3677, 3741, 1024, 45, 14, 1, false⟩, ⟨3741, 3805, 1024, 45, 12, 1, false⟩,
   ⟨3805, 3869, 1024, 45, 12, 1, false⟩, ⟨3869, 3933, 1024, 45, 11, 1, false⟩,
   ⟨3933, 3997, 1024, 45, 12, 1, false⟩, ⟨3997, 4061, 1024, 45, 12, 1, false⟩,
   ⟨4061, 4125, 1024, 45, 12, 1, false⟩, ⟨4125, 4189, 1024, 44, 13, 1, false⟩,
   ⟨4189, 4221, 1024, 44, 10, 1, false⟩, ⟨4221, 4253, 1024, 44, 10, 1, false⟩,
   ⟨4253, 4285, 1024, 44, 10, 1, false⟩, ⟨4285, 4317, 1024, 44, 10, 1, false⟩,
   ⟨4317, 4349, 1024, 44, 10, 1, false⟩, ⟨4349, 4381, 1024, 44, 10, 1, false⟩,
   ⟨4381, 4413, 1024, 44, 11, 1, false⟩, ⟨4413, 4445, 1024, 44, 11, 1, false⟩,
   ⟨4445, 4477, 1024, 44, 11, 1, false⟩, ⟨4477, 4509, 1024, 44, 11, 1, false⟩,
   ⟨4509, 4541, 1024, 44, 11, 1, false⟩, ⟨4541, 4573, 1024, 44, 11, 1, false⟩,
   ⟨4573, 4605, 1024, 44, 11, 1, false⟩, ⟨4605, 4637, 1024, 44, 11, 1, false⟩,
   ⟨4637, 4669, 1024, 44, 11, 1, false⟩, ⟨4669, 4701, 1024, 44, 11, 1, false⟩,
   ⟨4701, 4733, 1024, 44, 11, 1, false⟩, ⟨4733, 4765, 1024, 44, 11, 1, false⟩,
   ⟨4765, 4797, 1024, 44, 11, 1, false⟩, ⟨4797, 4829, 1024, 44, 10, 1, false⟩,
   ⟨4829, 4861, 1024, 44, 10, 1, false⟩, ⟨4861, 4893, 1024, 44, 10, 1, false⟩,
   ⟨4893, 4925, 1024, 44, 10, 1, false⟩, ⟨4925, 4957, 1024, 44, 10, 1, false⟩,
   ⟨4957, 4989, 1024, 44, 10, 1, false⟩, ⟨4989, 5021, 1024, 44, 9, 1, false⟩,
   ⟨5021, 5053, 1024, 44, 9, 1, false⟩, ⟨5053, 5117, 1024, 44, 13, 1, false⟩,
   ⟨5117, 5157, 1024, 44, 9, 1, false⟩, ⟨5157, 5197, 1024, 43, 9, 1, false⟩]
private theorem m7ba_00a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_00a_pPos m7ba_00a_pNeg m7ba_00a_pPosCol m7ba_00a_pNegCol
      1024 1027 2580 2585 2000 2 48 1 5197 1024 3357 1024 m7ba_00a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od2_g0_43 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_00a_od2_g0 :
    OnRect 1024 1027 2580 2585 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_00a_alpha 48 1 2
        3357 1024 5197 1024) :=
  m7ba_00a_gOddSeg 2 3357 1024 (by decide) 5197 1024 (by decide)
    m7ba_00a_od2_g0_boxes rfl m7ba_00a_od2_g0_ok

private theorem m7ba_00a_od3_g0_0 :
    m7ba_00a_odBoxOk 3
      ⟨128, 129, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_1 :
    m7ba_00a_odBoxOk 3
      ⟨129, 130, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_2 :
    m7ba_00a_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_3 :
    m7ba_00a_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_4 :
    m7ba_00a_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_5 :
    m7ba_00a_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_6 :
    m7ba_00a_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_7 :
    m7ba_00a_odBoxOk 3
      ⟨270, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_8 :
    m7ba_00a_odBoxOk 3
      ⟨271, 272, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_9 :
    m7ba_00a_odBoxOk 3
      ⟨272, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_10 :
    m7ba_00a_odBoxOk 3
      ⟨273, 274, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_11 :
    m7ba_00a_odBoxOk 3
      ⟨274, 275, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_12 :
    m7ba_00a_odBoxOk 3
      ⟨275, 276, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_13 :
    m7ba_00a_odBoxOk 3
      ⟨276, 277, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_14 :
    m7ba_00a_odBoxOk 3
      ⟨277, 278, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_15 :
    m7ba_00a_odBoxOk 3
      ⟨278, 279, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_16 :
    m7ba_00a_odBoxOk 3
      ⟨279, 280, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_17 :
    m7ba_00a_odBoxOk 3
      ⟨280, 281, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_18 :
    m7ba_00a_odBoxOk 3
      ⟨281, 282, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_19 :
    m7ba_00a_odBoxOk 3
      ⟨282, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_20 :
    m7ba_00a_odBoxOk 3
      ⟨283, 284, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_21 :
    m7ba_00a_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_22 :
    m7ba_00a_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_23 :
    m7ba_00a_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_24 :
    m7ba_00a_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_25 :
    m7ba_00a_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_26 :
    m7ba_00a_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_27 :
    m7ba_00a_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_28 :
    m7ba_00a_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_29 :
    m7ba_00a_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_30 :
    m7ba_00a_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_31 :
    m7ba_00a_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_32 :
    m7ba_00a_odBoxOk 3
      ⟨295, 297, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_33 :
    m7ba_00a_odBoxOk 3
      ⟨297, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_34 :
    m7ba_00a_odBoxOk 3
      ⟨299, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_35 :
    m7ba_00a_odBoxOk 3
      ⟨301, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_36 :
    m7ba_00a_odBoxOk 3
      ⟨303, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_37 :
    m7ba_00a_odBoxOk 3
      ⟨305, 307, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_38 :
    m7ba_00a_odBoxOk 3
      ⟨307, 309, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_39 :
    m7ba_00a_odBoxOk 3
      ⟨309, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_40 :
    m7ba_00a_odBoxOk 3
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_41 :
    m7ba_00a_odBoxOk 3
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_42 :
    m7ba_00a_odBoxOk 3
      ⟨315, 317, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_43 :
    m7ba_00a_odBoxOk 3
      ⟨317, 319, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_44 :
    m7ba_00a_odBoxOk 3
      ⟨319, 321, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_45 :
    m7ba_00a_odBoxOk 3
      ⟨321, 323, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_46 :
    m7ba_00a_odBoxOk 3
      ⟨323, 325, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_47 :
    m7ba_00a_odBoxOk 3
      ⟨325, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_48 :
    m7ba_00a_odBoxOk 3
      ⟨658, 663, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od3_g0_49 :
    m7ba_00a_odBoxOk 3
      ⟨663, 668, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m7ba_00a_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 11, 1, true⟩, ⟨129, 130, 32, 44, 11, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 14, 1, true⟩, ⟨270, 271, 64, 44, 12, 1, true⟩,
   ⟨271, 272, 64, 44, 13, 1, true⟩, ⟨272, 273, 64, 44, 13, 1, true⟩,
   ⟨273, 274, 64, 44, 13, 1, true⟩, ⟨274, 275, 64, 44, 14, 1, true⟩,
   ⟨275, 276, 64, 44, 14, 1, true⟩, ⟨276, 277, 64, 44, 15, 1, true⟩,
   ⟨277, 278, 64, 44, 15, 1, true⟩, ⟨278, 279, 64, 44, 16, 1, true⟩,
   ⟨279, 280, 64, 44, 16, 1, true⟩, ⟨280, 281, 64, 44, 15, 1, true⟩,
   ⟨281, 282, 64, 44, 15, 1, true⟩, ⟨282, 283, 64, 44, 14, 1, true⟩,
   ⟨283, 284, 64, 44, 14, 1, true⟩, ⟨284, 285, 64, 44, 13, 1, true⟩,
   ⟨285, 286, 64, 44, 13, 1, true⟩, ⟨286, 287, 64, 44, 13, 1, true⟩,
   ⟨287, 288, 64, 44, 13, 1, true⟩, ⟨288, 289, 64, 44, 13, 1, false⟩,
   ⟨289, 290, 64, 44, 12, 1, false⟩, ⟨290, 291, 64, 44, 12, 1, false⟩,
   ⟨291, 292, 64, 44, 12, 1, false⟩, ⟨292, 293, 64, 44, 12, 1, false⟩,
   ⟨293, 294, 64, 44, 12, 1, false⟩, ⟨294, 295, 64, 44, 12, 1, false⟩,
   ⟨295, 297, 64, 44, 14, 1, false⟩, ⟨297, 299, 64, 44, 13, 1, false⟩,
   ⟨299, 301, 64, 44, 12, 1, false⟩, ⟨301, 303, 64, 44, 12, 1, false⟩,
   ⟨303, 305, 64, 44, 12, 1, false⟩, ⟨305, 307, 64, 44, 11, 1, false⟩,
   ⟨307, 309, 64, 44, 11, 1, false⟩, ⟨309, 311, 64, 44, 11, 1, false⟩,
   ⟨311, 313, 64, 44, 11, 1, false⟩, ⟨313, 315, 64, 44, 11, 1, false⟩,
   ⟨315, 317, 64, 44, 10, 1, false⟩, ⟨317, 319, 64, 44, 10, 1, false⟩,
   ⟨319, 321, 64, 44, 10, 1, false⟩, ⟨321, 323, 64, 43, 10, 1, false⟩,
   ⟨323, 325, 64, 43, 10, 1, false⟩, ⟨325, 329, 64, 43, 12, 1, false⟩,
   ⟨658, 663, 128, 43, 10, 1, false⟩, ⟨663, 668, 128, 43, 10, 1, false⟩]
private theorem m7ba_00a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_00a_pPos m7ba_00a_pNeg m7ba_00a_pPosCol m7ba_00a_pNegCol
      1024 1027 2580 2585 2000 3 48 1 668 128 128 32 m7ba_00a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od3_g0_49 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_00a_od3_g0 :
    OnRect 1024 1027 2580 2585 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_00a_alpha 48 1 3
        128 32 668 128) :=
  m7ba_00a_gOddSeg 3 128 32 (by decide) 668 128 (by decide)
    m7ba_00a_od3_g0_boxes rfl m7ba_00a_od3_g0_ok

private theorem m7ba_00a_od4_g0_0 :
    m7ba_00a_odBoxOk 4
      ⟨6055, 6093, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od4_g0_1 :
    m7ba_00a_odBoxOk 4
      ⟨6093, 6131, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od4_g0_2 :
    m7ba_00a_odBoxOk 4
      ⟨6131, 6150, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od4_g0_3 :
    m7ba_00a_odBoxOk 4
      ⟨6150, 6169, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od4_g0_4 :
    m7ba_00a_odBoxOk 4
      ⟨6169, 6188, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od4_g0_5 :
    m7ba_00a_odBoxOk 4
      ⟨6188, 6207, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od4_g0_6 :
    m7ba_00a_odBoxOk 4
      ⟨6207, 6226, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od4_g0_7 :
    m7ba_00a_odBoxOk 4
      ⟨6226, 6245, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od4_g0_8 :
    m7ba_00a_odBoxOk 4
      ⟨6245, 6264, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od4_g0_9 :
    m7ba_00a_odBoxOk 4
      ⟨6264, 6283, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od4_g0_10 :
    m7ba_00a_odBoxOk 4
      ⟨6283, 6302, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od4_g0_11 :
    m7ba_00a_odBoxOk 4
      ⟨3151, 3170, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od4_g0_12 :
    m7ba_00a_odBoxOk 4
      ⟨6340, 6359, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private def m7ba_00a_od4_g0_boxes : List OddFastBox :=
  [⟨6055, 6093, 1024, 43, 11, 1, false⟩, ⟨6093, 6131, 1024, 43, 14, 1, false⟩,
   ⟨6131, 6150, 1024, 43, 11, 1, false⟩, ⟨6150, 6169, 1024, 42, 11, 1, false⟩,
   ⟨6169, 6188, 1024, 42, 11, 1, false⟩, ⟨6188, 6207, 1024, 42, 11, 1, false⟩,
   ⟨6207, 6226, 1024, 42, 11, 1, false⟩, ⟨6226, 6245, 1024, 42, 11, 1, false⟩,
   ⟨6245, 6264, 1024, 42, 11, 1, false⟩, ⟨6264, 6283, 1024, 42, 11, 1, false⟩,
   ⟨6283, 6302, 1024, 42, 10, 1, false⟩, ⟨3151, 3170, 512, 42, 12, 1, false⟩,
   ⟨6340, 6359, 1024, 42, 9, 1, false⟩]
private theorem m7ba_00a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_00a_pPos m7ba_00a_pNeg m7ba_00a_pPosCol m7ba_00a_pNegCol
      1024 1027 2580 2585 2000 4 48 1 6359 1024 6055 1024 m7ba_00a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od4_g0_12 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_00a_od4_g0 :
    OnRect 1024 1027 2580 2585 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_00a_alpha 48 1 4
        6055 1024 6359 1024) :=
  m7ba_00a_gOddSeg 4 6055 1024 (by decide) 6359 1024 (by decide)
    m7ba_00a_od4_g0_boxes rfl m7ba_00a_od4_g0_ok

private theorem m7ba_00a_od5_g0_0 :
    m7ba_00a_odBoxOk 5
      ⟨6465, 6497, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_1 :
    m7ba_00a_odBoxOk 5
      ⟨6497, 6529, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_2 :
    m7ba_00a_odBoxOk 5
      ⟨6529, 6561, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_3 :
    m7ba_00a_odBoxOk 5
      ⟨6561, 6593, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_4 :
    m7ba_00a_odBoxOk 5
      ⟨6593, 6625, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_5 :
    m7ba_00a_odBoxOk 5
      ⟨6625, 6657, 1024, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_6 :
    m7ba_00a_odBoxOk 5
      ⟨6657, 6673, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_7 :
    m7ba_00a_odBoxOk 5
      ⟨6673, 6689, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_8 :
    m7ba_00a_odBoxOk 5
      ⟨6689, 6705, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_9 :
    m7ba_00a_odBoxOk 5
      ⟨6705, 6721, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_10 :
    m7ba_00a_odBoxOk 5
      ⟨6721, 6737, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_11 :
    m7ba_00a_odBoxOk 5
      ⟨6737, 6753, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_12 :
    m7ba_00a_odBoxOk 5
      ⟨6753, 6785, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_13 :
    m7ba_00a_odBoxOk 5
      ⟨6785, 6817, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_14 :
    m7ba_00a_odBoxOk 5
      ⟨6817, 6849, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_15 :
    m7ba_00a_odBoxOk 5
      ⟨6849, 6881, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_16 :
    m7ba_00a_odBoxOk 5
      ⟨6881, 6913, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_17 :
    m7ba_00a_odBoxOk 5
      ⟨6913, 6945, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_18 :
    m7ba_00a_odBoxOk 5
      ⟨6945, 6977, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_19 :
    m7ba_00a_odBoxOk 5
      ⟨6977, 7009, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_20 :
    m7ba_00a_odBoxOk 5
      ⟨7009, 7041, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_21 :
    m7ba_00a_odBoxOk 5
      ⟨7041, 7073, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_22 :
    m7ba_00a_odBoxOk 5
      ⟨7073, 7105, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_23 :
    m7ba_00a_odBoxOk 5
      ⟨7105, 7137, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_24 :
    m7ba_00a_odBoxOk 5
      ⟨7137, 7169, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_25 :
    m7ba_00a_odBoxOk 5
      ⟨7169, 7201, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_26 :
    m7ba_00a_odBoxOk 5
      ⟨7201, 7233, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_27 :
    m7ba_00a_odBoxOk 5
      ⟨7233, 7265, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_28 :
    m7ba_00a_odBoxOk 5
      ⟨7265, 7297, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od5_g0_29 :
    m7ba_00a_odBoxOk 5
      ⟨7297, 7345, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m7ba_00a_od5_g0_boxes : List OddFastBox :=
  [⟨6465, 6497, 1024, 42, 11, 1, true⟩, ⟨6497, 6529, 1024, 42, 12, 1, true⟩,
   ⟨6529, 6561, 1024, 42, 12, 1, true⟩, ⟨6561, 6593, 1024, 42, 13, 1, true⟩,
   ⟨6593, 6625, 1024, 42, 14, 1, true⟩, ⟨6625, 6657, 1024, 42, 15, 1, true⟩,
   ⟨6657, 6673, 1024, 42, 11, 1, false⟩, ⟨6673, 6689, 1024, 42, 11, 1, false⟩,
   ⟨6689, 6705, 1024, 42, 11, 1, false⟩, ⟨6705, 6721, 1024, 42, 11, 1, false⟩,
   ⟨6721, 6737, 1024, 42, 11, 1, false⟩, ⟨6737, 6753, 1024, 42, 11, 1, false⟩,
   ⟨6753, 6785, 1024, 42, 15, 1, false⟩, ⟨6785, 6817, 1024, 42, 13, 1, false⟩,
   ⟨6817, 6849, 1024, 42, 12, 1, false⟩, ⟨6849, 6881, 1024, 42, 12, 1, false⟩,
   ⟨6881, 6913, 1024, 42, 12, 1, false⟩, ⟨6913, 6945, 1024, 42, 11, 1, false⟩,
   ⟨6945, 6977, 1024, 42, 11, 1, false⟩, ⟨6977, 7009, 1024, 42, 11, 1, false⟩,
   ⟨7009, 7041, 1024, 42, 11, 1, false⟩, ⟨7041, 7073, 1024, 42, 11, 1, false⟩,
   ⟨7073, 7105, 1024, 42, 11, 1, false⟩, ⟨7105, 7137, 1024, 42, 11, 1, false⟩,
   ⟨7137, 7169, 1024, 42, 11, 1, false⟩, ⟨7169, 7201, 1024, 41, 10, 1, false⟩,
   ⟨7201, 7233, 1024, 41, 10, 1, false⟩, ⟨7233, 7265, 1024, 41, 10, 1, false⟩,
   ⟨7265, 7297, 1024, 41, 10, 1, false⟩, ⟨7297, 7345, 1024, 41, 12, 1, false⟩]
private theorem m7ba_00a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_00a_pPos m7ba_00a_pNeg m7ba_00a_pPosCol m7ba_00a_pNegCol
      1024 1027 2580 2585 2000 5 48 1 7345 1024 6465 1024 m7ba_00a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od5_g0_29 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_00a_od5_g0 :
    OnRect 1024 1027 2580 2585 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_00a_alpha 48 1 5
        6465 1024 7345 1024) :=
  m7ba_00a_gOddSeg 5 6465 1024 (by decide) 7345 1024 (by decide)
    m7ba_00a_od5_g0_boxes rfl m7ba_00a_od5_g0_ok

private theorem m7ba_00a_od7_g0_0 :
    m7ba_00a_odBoxOk 7
      ⟨8627, 8651, 1024, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od7_g0_1 :
    m7ba_00a_odBoxOk 7
      ⟨8651, 8675, 1024, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od7_g0_2 :
    m7ba_00a_odBoxOk 7
      ⟨8675, 8699, 1024, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00a_od7_g0_3 :
    m7ba_00a_odBoxOk 7
      ⟨8699, 8723, 1024, 40, 11, 1, true⟩ = true := by
  decide +kernel
private def m7ba_00a_od7_g0_boxes : List OddFastBox :=
  [⟨8627, 8651, 1024, 40, 11, 1, true⟩, ⟨8651, 8675, 1024, 40, 11, 1, true⟩,
   ⟨8675, 8699, 1024, 40, 11, 1, true⟩, ⟨8699, 8723, 1024, 40, 11, 1, true⟩]
private theorem m7ba_00a_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_00a_pPos m7ba_00a_pNeg m7ba_00a_pPosCol m7ba_00a_pNegCol
      1024 1027 2580 2585 2000 7 48 1 8723 1024 8627 1024 m7ba_00a_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_00a_od7_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_00a_od7_g0 :
    OnRect 1024 1027 2580 2585 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_00a_alpha 48 1 7
        8627 1024 8723 1024) :=
  m7ba_00a_gOddSeg 7 8627 1024 (by decide) 8723 1024 (by decide)
    m7ba_00a_od7_g0_boxes rfl m7ba_00a_od7_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
