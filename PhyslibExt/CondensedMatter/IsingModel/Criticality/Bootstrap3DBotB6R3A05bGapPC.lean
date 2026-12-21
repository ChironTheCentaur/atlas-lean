/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A05bCore

/-!
# Tile-level gap boxes for `b6r3a_05b` (windows the parent `pcp010` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r3a_05b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20701 20708 55930 55940 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r3a_05b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r3a_05b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
    b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
    (by decide) (by decide) (by decide) b6r3a_05b_mat_ok
    b6r3a_05b_m11Col_ok b6r3a_05b_m12Col_ok b6r3a_05b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r3a_05b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r3a_05b_pPos b6r3a_05b_pNeg
      b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20701 20708 55930 55940 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_05b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r3a_05b_δ0I.Mem s35_scale
      (((55930 + 55940 - (20701 + 20708) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r3a_05b_hδI.Mem s35_scale
      (((55940 - 55930 + (20708 - 20701) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r3a_05b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r3a_05b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r3a_05b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r3a_05b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r3a_05b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r3a_05b_psi_ok
    b6r3a_05b_pPosCol_ok b6r3a_05b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r3a_05b_ev4_g0_0 :
    b6r3a_05b_evBoxOk 4
      ⟨1280, 1281, 256, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_g0_1 :
    b6r3a_05b_evBoxOk 4
      ⟨1281, 1282, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_g0_2 :
    b6r3a_05b_evBoxOk 4
      ⟨1282, 1283, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_g0_3 :
    b6r3a_05b_evBoxOk 4
      ⟨1283, 1284, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private def b6r3a_05b_ev4_g0_boxes : List EvenFastBox :=
  [⟨1280, 1281, 256, 26, 9, 1⟩, ⟨1281, 1282, 256, 26, 8, 1⟩, ⟨1282, 1283, 256, 26, 8, 1⟩,
   ⟨1283, 1284, 256, 26, 8, 1⟩]
private theorem b6r3a_05b_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1 1284 256 1280 256 b6r3a_05b_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r3a_05b_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r3a_05b_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r3a_05b_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r3a_05b_ev4_g0_3 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r3a_05b_ev4_g0 :
    OnRect 20701 20708 55930 55940 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r3a_05b_alpha 48 1 4
        1280 256 1284 256) :=
  b6r3a_05b_gEvenSeg 4 1280 256 (by decide) 1284 256 (by decide)
    b6r3a_05b_ev4_g0_boxes rfl b6r3a_05b_ev4_g0_ok

private theorem b6r3a_05b_od0_g0_0 :
    b6r3a_05b_odBoxOk 0
      ⟨1615, 1616, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od0_g0_1 :
    b6r3a_05b_odBoxOk 0
      ⟨1616, 1617, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od0_g0_2 :
    b6r3a_05b_odBoxOk 0
      ⟨1617, 1618, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od0_g0_3 :
    b6r3a_05b_odBoxOk 0
      ⟨1618, 1619, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r3a_05b_od0_g0_boxes : List OddFastBox :=
  [⟨1615, 1616, 256, 48, 14, 1, false⟩, ⟨1616, 1617, 256, 48, 14, 1, false⟩,
   ⟨1617, 1618, 256, 48, 14, 1, false⟩, ⟨1618, 1619, 256, 48, 14, 1, false⟩]
private theorem b6r3a_05b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 0 48 1 1619 256 1615 256 b6r3a_05b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od0_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r3a_05b_od0_g0 :
    OnRect 20701 20708 55930 55940 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_05b_alpha 48 1 0
        1615 256 1619 256) :=
  b6r3a_05b_gOddSeg 0 1615 256 (by decide) 1619 256 (by decide)
    b6r3a_05b_od0_g0_boxes rfl b6r3a_05b_od0_g0_ok

private theorem b6r3a_05b_od2_g0_0 :
    b6r3a_05b_odBoxOk 2
      ⟨4186, 4191, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g0_1 :
    b6r3a_05b_odBoxOk 2
      ⟨4191, 4196, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g0_2 :
    b6r3a_05b_odBoxOk 2
      ⟨4196, 4201, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g0_3 :
    b6r3a_05b_odBoxOk 2
      ⟨4201, 4206, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g0_4 :
    b6r3a_05b_odBoxOk 2
      ⟨4206, 4211, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g0_5 :
    b6r3a_05b_odBoxOk 2
      ⟨4211, 4216, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g0_6 :
    b6r3a_05b_odBoxOk 2
      ⟨4216, 4221, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g0_7 :
    b6r3a_05b_odBoxOk 2
      ⟨4221, 4226, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g0_8 :
    b6r3a_05b_odBoxOk 2
      ⟨4226, 4231, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g0_9 :
    b6r3a_05b_odBoxOk 2
      ⟨4231, 4236, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g0_10 :
    b6r3a_05b_odBoxOk 2
      ⟨4236, 4241, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g0_11 :
    b6r3a_05b_odBoxOk 2
      ⟨4241, 4246, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g0_12 :
    b6r3a_05b_odBoxOk 2
      ⟨4246, 4251, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g0_13 :
    b6r3a_05b_odBoxOk 2
      ⟨4251, 4256, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g0_14 :
    b6r3a_05b_odBoxOk 2
      ⟨4256, 4261, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g0_15 :
    b6r3a_05b_odBoxOk 2
      ⟨4261, 4266, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r3a_05b_od2_g0_boxes : List OddFastBox :=
  [⟨4186, 4191, 1024, 50, 15, 1, false⟩, ⟨4191, 4196, 1024, 50, 15, 1, false⟩,
   ⟨4196, 4201, 1024, 50, 15, 1, false⟩, ⟨4201, 4206, 1024, 50, 15, 1, false⟩,
   ⟨4206, 4211, 1024, 50, 15, 1, false⟩, ⟨4211, 4216, 1024, 50, 15, 1, false⟩,
   ⟨4216, 4221, 1024, 50, 15, 1, false⟩, ⟨4221, 4226, 1024, 50, 15, 1, false⟩,
   ⟨4226, 4231, 1024, 50, 15, 1, false⟩, ⟨4231, 4236, 1024, 50, 15, 1, false⟩,
   ⟨4236, 4241, 1024, 50, 15, 1, false⟩, ⟨4241, 4246, 1024, 50, 15, 1, false⟩,
   ⟨4246, 4251, 1024, 50, 15, 1, false⟩, ⟨4251, 4256, 1024, 50, 15, 1, false⟩,
   ⟨4256, 4261, 1024, 50, 15, 1, false⟩, ⟨4261, 4266, 1024, 50, 15, 1, false⟩]
private theorem b6r3a_05b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 2 48 1 4266 1024 4186 1024 b6r3a_05b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6r3a_05b_od2_g0 :
    OnRect 20701 20708 55930 55940 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_05b_alpha 48 1 2
        4186 1024 4266 1024) :=
  b6r3a_05b_gOddSeg 2 4186 1024 (by decide) 4266 1024 (by decide)
    b6r3a_05b_od2_g0_boxes rfl b6r3a_05b_od2_g0_ok

private theorem b6r3a_05b_od2_g1_0 :
    b6r3a_05b_odBoxOk 2
      ⟨11632, 11647, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_1 :
    b6r3a_05b_odBoxOk 2
      ⟨11647, 11662, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_2 :
    b6r3a_05b_odBoxOk 2
      ⟨11662, 11677, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_3 :
    b6r3a_05b_odBoxOk 2
      ⟨11677, 11692, 2048, 49, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_4 :
    b6r3a_05b_odBoxOk 2
      ⟨23384, 23399, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_5 :
    b6r3a_05b_odBoxOk 2
      ⟨23399, 23414, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_6 :
    b6r3a_05b_odBoxOk 2
      ⟨23414, 23429, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_7 :
    b6r3a_05b_odBoxOk 2
      ⟨23429, 23444, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_8 :
    b6r3a_05b_odBoxOk 2
      ⟨23444, 23459, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_9 :
    b6r3a_05b_odBoxOk 2
      ⟨23459, 23474, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_10 :
    b6r3a_05b_odBoxOk 2
      ⟨23474, 23489, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_11 :
    b6r3a_05b_odBoxOk 2
      ⟨23489, 23504, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_12 :
    b6r3a_05b_odBoxOk 2
      ⟨23504, 23519, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_13 :
    b6r3a_05b_odBoxOk 2
      ⟨23519, 23534, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_14 :
    b6r3a_05b_odBoxOk 2
      ⟨23534, 23549, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_15 :
    b6r3a_05b_odBoxOk 2
      ⟨23549, 23564, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_16 :
    b6r3a_05b_odBoxOk 2
      ⟨23564, 23579, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_17 :
    b6r3a_05b_odBoxOk 2
      ⟨23579, 23594, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_18 :
    b6r3a_05b_odBoxOk 2
      ⟨23594, 23609, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_19 :
    b6r3a_05b_odBoxOk 2
      ⟨23609, 23624, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_20 :
    b6r3a_05b_odBoxOk 2
      ⟨23624, 23639, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_21 :
    b6r3a_05b_odBoxOk 2
      ⟨23639, 23654, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_22 :
    b6r3a_05b_odBoxOk 2
      ⟨23654, 23669, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_23 :
    b6r3a_05b_odBoxOk 2
      ⟨23669, 23684, 4096, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_24 :
    b6r3a_05b_odBoxOk 2
      ⟨23684, 23699, 4096, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_25 :
    b6r3a_05b_odBoxOk 2
      ⟨23699, 23714, 4096, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_26 :
    b6r3a_05b_odBoxOk 2
      ⟨23714, 23729, 4096, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_27 :
    b6r3a_05b_odBoxOk 2
      ⟨23729, 23744, 4096, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_28 :
    b6r3a_05b_odBoxOk 2
      ⟨23744, 23759, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_29 :
    b6r3a_05b_odBoxOk 2
      ⟨23759, 23774, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_30 :
    b6r3a_05b_odBoxOk 2
      ⟨23774, 23789, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_31 :
    b6r3a_05b_odBoxOk 2
      ⟨23789, 23804, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_32 :
    b6r3a_05b_odBoxOk 2
      ⟨23804, 23819, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_33 :
    b6r3a_05b_odBoxOk 2
      ⟨23819, 23834, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_34 :
    b6r3a_05b_odBoxOk 2
      ⟨23834, 23849, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_35 :
    b6r3a_05b_odBoxOk 2
      ⟨23849, 23864, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_36 :
    b6r3a_05b_odBoxOk 2
      ⟨23864, 23879, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_37 :
    b6r3a_05b_odBoxOk 2
      ⟨23879, 23894, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_38 :
    b6r3a_05b_odBoxOk 2
      ⟨23894, 23909, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_39 :
    b6r3a_05b_odBoxOk 2
      ⟨23909, 23924, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_40 :
    b6r3a_05b_odBoxOk 2
      ⟨23924, 23939, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_41 :
    b6r3a_05b_odBoxOk 2
      ⟨23939, 23954, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_42 :
    b6r3a_05b_odBoxOk 2
      ⟨23954, 23969, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_43 :
    b6r3a_05b_odBoxOk 2
      ⟨23969, 23984, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_44 :
    b6r3a_05b_odBoxOk 2
      ⟨23984, 23999, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_45 :
    b6r3a_05b_odBoxOk 2
      ⟨23999, 24014, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_46 :
    b6r3a_05b_odBoxOk 2
      ⟨24014, 24029, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_47 :
    b6r3a_05b_odBoxOk 2
      ⟨24029, 24044, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_48 :
    b6r3a_05b_odBoxOk 2
      ⟨24044, 24059, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_49 :
    b6r3a_05b_odBoxOk 2
      ⟨24059, 24089, 4096, 49, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_50 :
    b6r3a_05b_odBoxOk 2
      ⟨24089, 24119, 4096, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_51 :
    b6r3a_05b_odBoxOk 2
      ⟨24119, 24149, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_52 :
    b6r3a_05b_odBoxOk 2
      ⟨24149, 24179, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_53 :
    b6r3a_05b_odBoxOk 2
      ⟨48358, 48403, 8192, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_g1_54 :
    b6r3a_05b_odBoxOk 2
      ⟨48403, 48448, 8192, 49, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r3a_05b_od2_g1_boxes : List OddFastBox :=
  [⟨11632, 11647, 2048, 49, 15, 1, false⟩, ⟨11647, 11662, 2048, 49, 16, 1, false⟩,
   ⟨11662, 11677, 2048, 49, 16, 1, false⟩, ⟨11677, 11692, 2048, 49, 17, 1, false⟩,
   ⟨23384, 23399, 4096, 49, 15, 1, false⟩, ⟨23399, 23414, 4096, 49, 15, 1, false⟩,
   ⟨23414, 23429, 4096, 49, 15, 1, false⟩, ⟨23429, 23444, 4096, 49, 15, 1, false⟩,
   ⟨23444, 23459, 4096, 49, 15, 1, false⟩, ⟨23459, 23474, 4096, 49, 15, 1, false⟩,
   ⟨23474, 23489, 4096, 49, 15, 1, false⟩, ⟨23489, 23504, 4096, 49, 15, 1, false⟩,
   ⟨23504, 23519, 4096, 49, 15, 1, false⟩, ⟨23519, 23534, 4096, 49, 15, 1, false⟩,
   ⟨23534, 23549, 4096, 49, 15, 1, false⟩, ⟨23549, 23564, 4096, 49, 15, 1, false⟩,
   ⟨23564, 23579, 4096, 49, 15, 1, false⟩, ⟨23579, 23594, 4096, 49, 15, 1, false⟩,
   ⟨23594, 23609, 4096, 49, 15, 1, false⟩, ⟨23609, 23624, 4096, 49, 15, 1, false⟩,
   ⟨23624, 23639, 4096, 49, 15, 1, false⟩, ⟨23639, 23654, 4096, 49, 15, 1, false⟩,
   ⟨23654, 23669, 4096, 49, 15, 1, false⟩, ⟨23669, 23684, 4096, 49, 16, 1, false⟩,
   ⟨23684, 23699, 4096, 49, 16, 1, false⟩, ⟨23699, 23714, 4096, 49, 16, 1, false⟩,
   ⟨23714, 23729, 4096, 49, 16, 1, false⟩, ⟨23729, 23744, 4096, 49, 16, 1, false⟩,
   ⟨23744, 23759, 4096, 49, 15, 1, false⟩, ⟨23759, 23774, 4096, 49, 15, 1, false⟩,
   ⟨23774, 23789, 4096, 49, 15, 1, false⟩, ⟨23789, 23804, 4096, 49, 15, 1, false⟩,
   ⟨23804, 23819, 4096, 49, 15, 1, false⟩, ⟨23819, 23834, 4096, 49, 15, 1, false⟩,
   ⟨23834, 23849, 4096, 49, 15, 1, false⟩, ⟨23849, 23864, 4096, 49, 15, 1, false⟩,
   ⟨23864, 23879, 4096, 49, 15, 1, false⟩, ⟨23879, 23894, 4096, 49, 15, 1, false⟩,
   ⟨23894, 23909, 4096, 49, 15, 1, false⟩, ⟨23909, 23924, 4096, 49, 15, 1, false⟩,
   ⟨23924, 23939, 4096, 49, 15, 1, false⟩, ⟨23939, 23954, 4096, 49, 15, 1, false⟩,
   ⟨23954, 23969, 4096, 49, 15, 1, false⟩, ⟨23969, 23984, 4096, 49, 15, 1, false⟩,
   ⟨23984, 23999, 4096, 49, 15, 1, false⟩, ⟨23999, 24014, 4096, 49, 15, 1, false⟩,
   ⟨24014, 24029, 4096, 49, 15, 1, false⟩, ⟨24029, 24044, 4096, 49, 15, 1, false⟩,
   ⟨24044, 24059, 4096, 49, 15, 1, false⟩, ⟨24059, 24089, 4096, 49, 17, 1, false⟩,
   ⟨24089, 24119, 4096, 49, 16, 1, false⟩, ⟨24119, 24149, 4096, 49, 15, 1, false⟩,
   ⟨24149, 24179, 4096, 49, 15, 1, false⟩, ⟨48358, 48403, 8192, 49, 14, 1, false⟩,
   ⟨48403, 48448, 8192, 49, 14, 1, false⟩]
private theorem b6r3a_05b_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 2 48 1 48448 8192 11632 2048 b6r3a_05b_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_38 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_39 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_40 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_41 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_42 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_43 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_44 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_45 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_46 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_47 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_48 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_49 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_50 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_51 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_52 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_53 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od2_g1_54 <|
  checkOddSegFast_nil (by decide)

private theorem b6r3a_05b_od2_g1 :
    OnRect 20701 20708 55930 55940 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_05b_alpha 48 1 2
        11632 2048 48448 8192) :=
  b6r3a_05b_gOddSeg 2 11632 2048 (by decide) 48448 8192 (by decide)
    b6r3a_05b_od2_g1_boxes rfl b6r3a_05b_od2_g1_ok

private theorem b6r3a_05b_od3_g0_0 :
    b6r3a_05b_odBoxOk 3
      ⟨4719, 4724, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_1 :
    b6r3a_05b_odBoxOk 3
      ⟨4724, 4729, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_2 :
    b6r3a_05b_odBoxOk 3
      ⟨9458, 9463, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_3 :
    b6r3a_05b_odBoxOk 3
      ⟨9463, 9468, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_4 :
    b6r3a_05b_odBoxOk 3
      ⟨9468, 9473, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_5 :
    b6r3a_05b_odBoxOk 3
      ⟨9473, 9478, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_6 :
    b6r3a_05b_odBoxOk 3
      ⟨9478, 9483, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_7 :
    b6r3a_05b_odBoxOk 3
      ⟨9483, 9488, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_8 :
    b6r3a_05b_odBoxOk 3
      ⟨9488, 9493, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_9 :
    b6r3a_05b_odBoxOk 3
      ⟨9493, 9498, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_10 :
    b6r3a_05b_odBoxOk 3
      ⟨9498, 9503, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_11 :
    b6r3a_05b_odBoxOk 3
      ⟨9503, 9508, 2048, 50, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_12 :
    b6r3a_05b_odBoxOk 3
      ⟨19016, 19021, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_13 :
    b6r3a_05b_odBoxOk 3
      ⟨19021, 19026, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_14 :
    b6r3a_05b_odBoxOk 3
      ⟨19026, 19031, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_15 :
    b6r3a_05b_odBoxOk 3
      ⟨19031, 19036, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_16 :
    b6r3a_05b_odBoxOk 3
      ⟨19036, 19041, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_17 :
    b6r3a_05b_odBoxOk 3
      ⟨19041, 19046, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_18 :
    b6r3a_05b_odBoxOk 3
      ⟨9523, 9528, 2048, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_19 :
    b6r3a_05b_odBoxOk 3
      ⟨9528, 9533, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_20 :
    b6r3a_05b_odBoxOk 3
      ⟨9533, 9538, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_21 :
    b6r3a_05b_odBoxOk 3
      ⟨9538, 9543, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_22 :
    b6r3a_05b_odBoxOk 3
      ⟨9543, 9548, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_23 :
    b6r3a_05b_odBoxOk 3
      ⟨9548, 9553, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_24 :
    b6r3a_05b_odBoxOk 3
      ⟨9553, 9558, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_25 :
    b6r3a_05b_odBoxOk 3
      ⟨9558, 9563, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_26 :
    b6r3a_05b_odBoxOk 3
      ⟨9563, 9568, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_27 :
    b6r3a_05b_odBoxOk 3
      ⟨4784, 4789, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_28 :
    b6r3a_05b_odBoxOk 3
      ⟨4789, 4794, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od3_g0_29 :
    b6r3a_05b_odBoxOk 3
      ⟨4794, 4799, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private def b6r3a_05b_od3_g0_boxes : List OddFastBox :=
  [⟨4719, 4724, 1024, 50, 16, 1, false⟩, ⟨4724, 4729, 1024, 50, 18, 1, false⟩,
   ⟨9458, 9463, 2048, 50, 16, 1, false⟩, ⟨9463, 9468, 2048, 50, 16, 1, false⟩,
   ⟨9468, 9473, 2048, 50, 16, 1, false⟩, ⟨9473, 9478, 2048, 50, 16, 1, false⟩,
   ⟨9478, 9483, 2048, 50, 16, 1, false⟩, ⟨9483, 9488, 2048, 50, 16, 1, false⟩,
   ⟨9488, 9493, 2048, 50, 17, 1, false⟩, ⟨9493, 9498, 2048, 50, 18, 1, false⟩,
   ⟨9498, 9503, 2048, 50, 18, 1, false⟩, ⟨9503, 9508, 2048, 50, 20, 1, false⟩,
   ⟨19016, 19021, 4096, 50, 17, 1, false⟩, ⟨19021, 19026, 4096, 50, 17, 1, false⟩,
   ⟨19026, 19031, 4096, 50, 17, 1, false⟩, ⟨19031, 19036, 4096, 50, 17, 1, false⟩,
   ⟨19036, 19041, 4096, 50, 17, 1, false⟩, ⟨19041, 19046, 4096, 50, 17, 1, false⟩,
   ⟨9523, 9528, 2048, 50, 19, 1, false⟩, ⟨9528, 9533, 2048, 50, 18, 1, false⟩,
   ⟨9533, 9538, 2048, 50, 17, 1, false⟩, ⟨9538, 9543, 2048, 50, 17, 1, false⟩,
   ⟨9543, 9548, 2048, 50, 16, 1, false⟩, ⟨9548, 9553, 2048, 50, 16, 1, false⟩,
   ⟨9553, 9558, 2048, 50, 16, 1, false⟩, ⟨9558, 9563, 2048, 50, 16, 1, false⟩,
   ⟨9563, 9568, 2048, 50, 16, 1, false⟩, ⟨4784, 4789, 1024, 50, 18, 1, false⟩,
   ⟨4789, 4794, 1024, 50, 16, 1, false⟩, ⟨4794, 4799, 1024, 50, 16, 1, false⟩]
private theorem b6r3a_05b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 3 48 1 4799 1024 4719 1024 b6r3a_05b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od3_g0_29 <|
  checkOddSegFast_nil (by decide)

private theorem b6r3a_05b_od3_g0 :
    OnRect 20701 20708 55930 55940 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_05b_alpha 48 1 3
        4719 1024 4799 1024) :=
  b6r3a_05b_gOddSeg 3 4719 1024 (by decide) 4799 1024 (by decide)
    b6r3a_05b_od3_g0_boxes rfl b6r3a_05b_od3_g0_ok

private theorem b6r3a_05b_od4_g0_0 :
    b6r3a_05b_odBoxOk 4
      ⟨1565, 1567, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od4_g0_1 :
    b6r3a_05b_odBoxOk 4
      ⟨1567, 1569, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od4_g0_2 :
    b6r3a_05b_odBoxOk 4
      ⟨1569, 1571, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od4_g0_3 :
    b6r3a_05b_odBoxOk 4
      ⟨1571, 1573, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r3a_05b_od4_g0_boxes : List OddFastBox :=
  [⟨1565, 1567, 256, 42, 15, 1, false⟩, ⟨1567, 1569, 256, 42, 15, 1, false⟩,
   ⟨1569, 1571, 256, 42, 15, 1, false⟩, ⟨1571, 1573, 256, 42, 14, 1, false⟩]
private theorem b6r3a_05b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 4 48 1 1573 256 1565 256 b6r3a_05b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od4_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r3a_05b_od4_g0 :
    OnRect 20701 20708 55930 55940 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_05b_alpha 48 1 4
        1565 256 1573 256) :=
  b6r3a_05b_gOddSeg 4 1565 256 (by decide) 1573 256 (by decide)
    b6r3a_05b_od4_g0_boxes rfl b6r3a_05b_od4_g0_ok

private theorem b6r3a_05b_od6_g0_0 :
    b6r3a_05b_odBoxOk 6
      ⟨8135, 8139, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od6_g0_1 :
    b6r3a_05b_odBoxOk 6
      ⟨8139, 8143, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od6_g0_2 :
    b6r3a_05b_odBoxOk 6
      ⟨8143, 8151, 1024, 41, 16, 1, false⟩ = true := by
  decide +kernel
private def b6r3a_05b_od6_g0_boxes : List OddFastBox :=
  [⟨8135, 8139, 1024, 47, 13, 1, false⟩, ⟨8139, 8143, 1024, 47, 13, 1, false⟩,
   ⟨8143, 8151, 1024, 41, 16, 1, false⟩]
private theorem b6r3a_05b_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 6 48 1 8151 1024 8135 1024 b6r3a_05b_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3a_05b_od6_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem b6r3a_05b_od6_g0 :
    OnRect 20701 20708 55930 55940 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3a_05b_alpha 48 1 6
        8135 1024 8151 1024) :=
  b6r3a_05b_gOddSeg 6 8135 1024 (by decide) 8151 1024 (by decide)
    b6r3a_05b_od6_g0_boxes rfl b6r3a_05b_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
