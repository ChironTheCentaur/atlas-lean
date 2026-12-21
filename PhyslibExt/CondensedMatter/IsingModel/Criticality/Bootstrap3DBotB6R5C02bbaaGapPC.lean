/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02bbaaCore

/-!
# Tile-level gap boxes for `b6r5c_02bbaa` (windows the parent `pcp003` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r5c_02bbaa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r5c_02bbaa_m11 b6r5c_02bbaa_m12 b6r5c_02bbaa_m22
      b6r5c_02bbaa_m11Col b6r5c_02bbaa_m12Col b6r5c_02bbaa_m22Col
      b6r5c_02bbaa_hsI b6r5c_02bbaa_hσI b6r5c_02bbaa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 82818 82825 223840 223856 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r5c_02bbaa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r5c_02bbaa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r5c_02bbaa_m11 b6r5c_02bbaa_m12 b6r5c_02bbaa_m22
    b6r5c_02bbaa_m11Col b6r5c_02bbaa_m12Col b6r5c_02bbaa_m22Col
    (by decide) (by decide) (by decide) b6r5c_02bbaa_mat_ok
    b6r5c_02bbaa_m11Col_ok b6r5c_02bbaa_m12Col_ok b6r5c_02bbaa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r5c_02bbaa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg
      b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 82818 82825 223840 223856 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5c_02bbaa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r5c_02bbaa_δ0I.Mem s35_scale
      (((223840 + 223856 - (82818 + 82825) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r5c_02bbaa_hδI.Mem s35_scale
      (((223856 - 223840 + (82825 - 82818) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r5c_02bbaa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r5c_02bbaa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r5c_02bbaa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r5c_02bbaa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r5c_02bbaa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r5c_02bbaa_psi_ok
    b6r5c_02bbaa_pPosCol_ok b6r5c_02bbaa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r5c_02bbaa_ev2_g0_0 :
    b6r5c_02bbaa_evBoxOk 2
      ⟨1536, 1537, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_ev2_g0_1 :
    b6r5c_02bbaa_evBoxOk 2
      ⟨1537, 1539, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_ev2_g0_2 :
    b6r5c_02bbaa_evBoxOk 2
      ⟨1539, 1543, 512, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_ev2_g0_3 :
    b6r5c_02bbaa_evBoxOk 2
      ⟨1543, 1544, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private def b6r5c_02bbaa_ev2_g0_boxes : List EvenFastBox :=
  [⟨1536, 1537, 512, 27, 8, 1⟩, ⟨1537, 1539, 512, 27, 7, 1⟩, ⟨1539, 1543, 512, 23, 7, 1⟩,
   ⟨1543, 1544, 512, 27, 7, 1⟩]
private theorem b6r5c_02bbaa_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_m11 b6r5c_02bbaa_m12 b6r5c_02bbaa_m22
      b6r5c_02bbaa_m11Col b6r5c_02bbaa_m12Col b6r5c_02bbaa_m22Col
      b6r5c_02bbaa_hsI b6r5c_02bbaa_hσI b6r5c_02bbaa_heI
      2 48 1 1544 512 1536 512 b6r5c_02bbaa_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r5c_02bbaa_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r5c_02bbaa_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r5c_02bbaa_ev2_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r5c_02bbaa_ev2_g0_3 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r5c_02bbaa_ev2_g0 :
    OnRect 82818 82825 223840 223856 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r5c_02bbaa_alpha 48 1 2
        1536 512 1544 512) :=
  b6r5c_02bbaa_gEvenSeg 2 1536 512 (by decide) 1544 512 (by decide)
    b6r5c_02bbaa_ev2_g0_boxes rfl b6r5c_02bbaa_ev2_g0_ok

private theorem b6r5c_02bbaa_ev4_g0_0 :
    b6r5c_02bbaa_evBoxOk 4
      ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_ev4_g0_1 :
    b6r5c_02bbaa_evBoxOk 4
      ⟨1281, 1282, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_ev4_g0_2 :
    b6r5c_02bbaa_evBoxOk 4
      ⟨1282, 1283, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_ev4_g0_3 :
    b6r5c_02bbaa_evBoxOk 4
      ⟨1283, 1284, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private def b6r5c_02bbaa_ev4_g0_boxes : List EvenFastBox :=
  [⟨1280, 1281, 256, 26, 7, 1⟩, ⟨1281, 1282, 256, 26, 7, 1⟩, ⟨1282, 1283, 256, 26, 7, 1⟩,
   ⟨1283, 1284, 256, 26, 7, 1⟩]
private theorem b6r5c_02bbaa_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_m11 b6r5c_02bbaa_m12 b6r5c_02bbaa_m22
      b6r5c_02bbaa_m11Col b6r5c_02bbaa_m12Col b6r5c_02bbaa_m22Col
      b6r5c_02bbaa_hsI b6r5c_02bbaa_hσI b6r5c_02bbaa_heI
      4 48 1 1284 256 1280 256 b6r5c_02bbaa_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r5c_02bbaa_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r5c_02bbaa_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r5c_02bbaa_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r5c_02bbaa_ev4_g0_3 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r5c_02bbaa_ev4_g0 :
    OnRect 82818 82825 223840 223856 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r5c_02bbaa_alpha 48 1 4
        1280 256 1284 256) :=
  b6r5c_02bbaa_gEvenSeg 4 1280 256 (by decide) 1284 256 (by decide)
    b6r5c_02bbaa_ev4_g0_boxes rfl b6r5c_02bbaa_ev4_g0_ok

private theorem b6r5c_02bbaa_od0_g0_0 :
    b6r5c_02bbaa_odBoxOk 0
      ⟨3215, 3217, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od0_g0_1 :
    b6r5c_02bbaa_odBoxOk 0
      ⟨3217, 3219, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od0_g0_2 :
    b6r5c_02bbaa_odBoxOk 0
      ⟨3219, 3221, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od0_g0_3 :
    b6r5c_02bbaa_odBoxOk 0
      ⟨3221, 3223, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r5c_02bbaa_od0_g0_boxes : List OddFastBox :=
  [⟨3215, 3217, 512, 48, 14, 1, false⟩, ⟨3217, 3219, 512, 48, 14, 1, false⟩,
   ⟨3219, 3221, 512, 48, 14, 1, false⟩, ⟨3221, 3223, 512, 48, 14, 1, false⟩]
private theorem b6r5c_02bbaa_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 0 48 1 3223 512 3215 512 b6r5c_02bbaa_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od0_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r5c_02bbaa_od0_g0 :
    OnRect 82818 82825 223840 223856 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5c_02bbaa_alpha 48 1 0
        3215 512 3223 512) :=
  b6r5c_02bbaa_gOddSeg 0 3215 512 (by decide) 3223 512 (by decide)
    b6r5c_02bbaa_od0_g0_boxes rfl b6r5c_02bbaa_od0_g0_ok

private theorem b6r5c_02bbaa_od2_g0_0 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4201, 4209, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_g0_1 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4209, 4213, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_g0_2 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4213, 4217, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_g0_3 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4217, 4221, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_g0_4 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4221, 4225, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_g0_5 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4225, 4229, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_g0_6 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4229, 4233, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_g0_7 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4233, 4237, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_g0_8 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4237, 4245, 1024, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_g0_9 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4245, 4253, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_g0_10 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4253, 4259, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_g0_11 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4259, 4265, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r5c_02bbaa_od2_g0_boxes : List OddFastBox :=
  [⟨4201, 4209, 1024, 44, 16, 1, false⟩, ⟨4209, 4213, 1024, 50, 15, 1, false⟩,
   ⟨4213, 4217, 1024, 50, 15, 1, false⟩, ⟨4217, 4221, 1024, 50, 15, 1, false⟩,
   ⟨4221, 4225, 1024, 50, 15, 1, false⟩, ⟨4225, 4229, 1024, 50, 15, 1, false⟩,
   ⟨4229, 4233, 1024, 50, 15, 1, false⟩, ⟨4233, 4237, 1024, 50, 15, 1, false⟩,
   ⟨4237, 4245, 1024, 44, 17, 1, false⟩, ⟨4245, 4253, 1024, 44, 16, 1, false⟩,
   ⟨4253, 4259, 1024, 50, 15, 1, false⟩, ⟨4259, 4265, 1024, 50, 15, 1, false⟩]
private theorem b6r5c_02bbaa_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 2 48 1 4265 1024 4201 1024 b6r5c_02bbaa_od2_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g0_11 <|
  checkOddSegFast_nil (by decide)

private theorem b6r5c_02bbaa_od2_g0 :
    OnRect 82818 82825 223840 223856 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5c_02bbaa_alpha 48 1 2
        4201 1024 4265 1024) :=
  b6r5c_02bbaa_gOddSeg 2 4201 1024 (by decide) 4265 1024 (by decide)
    b6r5c_02bbaa_od2_g0_boxes rfl b6r5c_02bbaa_od2_g0_ok

private theorem b6r5c_02bbaa_od2_g1_0 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2950, 2953, 512, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_g1_1 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2953, 2956, 512, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_g1_2 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2956, 2959, 512, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_g1_3 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2959, 2962, 512, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_g1_4 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2962, 2965, 512, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_g1_5 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2965, 2968, 512, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_g1_6 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2968, 2971, 512, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_g1_7 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2971, 2974, 512, 49, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r5c_02bbaa_od2_g1_boxes : List OddFastBox :=
  [⟨2950, 2953, 512, 49, 15, 1, false⟩, ⟨2953, 2956, 512, 49, 15, 1, false⟩,
   ⟨2956, 2959, 512, 49, 15, 1, false⟩, ⟨2959, 2962, 512, 49, 15, 1, false⟩,
   ⟨2962, 2965, 512, 49, 15, 1, false⟩, ⟨2965, 2968, 512, 49, 15, 1, false⟩,
   ⟨2968, 2971, 512, 49, 14, 1, false⟩, ⟨2971, 2974, 512, 49, 14, 1, false⟩]
private theorem b6r5c_02bbaa_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 2 48 1 2974 512 2950 512 b6r5c_02bbaa_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_g1_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6r5c_02bbaa_od2_g1 :
    OnRect 82818 82825 223840 223856 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5c_02bbaa_alpha 48 1 2
        2950 512 2974 512) :=
  b6r5c_02bbaa_gOddSeg 2 2950 512 (by decide) 2974 512 (by decide)
    b6r5c_02bbaa_od2_g1_boxes rfl b6r5c_02bbaa_od2_g1_ok

private theorem b6r5c_02bbaa_od3_g0_0 :
    b6r5c_02bbaa_odBoxOk 3
      ⟨2371, 2373, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od3_g0_1 :
    b6r5c_02bbaa_odBoxOk 3
      ⟨2373, 2375, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od3_g0_2 :
    b6r5c_02bbaa_odBoxOk 3
      ⟨2375, 2377, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od3_g0_3 :
    b6r5c_02bbaa_odBoxOk 3
      ⟨2377, 2379, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od3_g0_4 :
    b6r5c_02bbaa_odBoxOk 3
      ⟨2379, 2381, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od3_g0_5 :
    b6r5c_02bbaa_odBoxOk 3
      ⟨2381, 2383, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od3_g0_6 :
    b6r5c_02bbaa_odBoxOk 3
      ⟨2383, 2385, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od3_g0_7 :
    b6r5c_02bbaa_odBoxOk 3
      ⟨2385, 2387, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r5c_02bbaa_od3_g0_boxes : List OddFastBox :=
  [⟨2371, 2373, 512, 50, 15, 1, false⟩, ⟨2373, 2375, 512, 50, 15, 1, false⟩,
   ⟨2375, 2377, 512, 50, 15, 1, false⟩, ⟨2377, 2379, 512, 50, 15, 1, false⟩,
   ⟨2379, 2381, 512, 50, 15, 1, false⟩, ⟨2381, 2383, 512, 50, 15, 1, false⟩,
   ⟨2383, 2385, 512, 50, 15, 1, false⟩, ⟨2385, 2387, 512, 50, 14, 1, false⟩]
private theorem b6r5c_02bbaa_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 3 48 1 2387 512 2371 512 b6r5c_02bbaa_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od3_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6r5c_02bbaa_od3_g0 :
    OnRect 82818 82825 223840 223856 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5c_02bbaa_alpha 48 1 3
        2371 512 2387 512) :=
  b6r5c_02bbaa_gOddSeg 3 2371 512 (by decide) 2387 512 (by decide)
    b6r5c_02bbaa_od3_g0_boxes rfl b6r5c_02bbaa_od3_g0_ok

private theorem b6r5c_02bbaa_od4_g0_0 :
    b6r5c_02bbaa_odBoxOk 4
      ⟨3131, 3133, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od4_g0_1 :
    b6r5c_02bbaa_odBoxOk 4
      ⟨3133, 3135, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od4_g0_2 :
    b6r5c_02bbaa_odBoxOk 4
      ⟨3135, 3137, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od4_g0_3 :
    b6r5c_02bbaa_odBoxOk 4
      ⟨3137, 3139, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r5c_02bbaa_od4_g0_boxes : List OddFastBox :=
  [⟨3131, 3133, 512, 48, 14, 1, false⟩, ⟨3133, 3135, 512, 48, 14, 1, false⟩,
   ⟨3135, 3137, 512, 48, 14, 1, false⟩, ⟨3137, 3139, 512, 48, 14, 1, false⟩]
private theorem b6r5c_02bbaa_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 4 48 1 3139 512 3131 512 b6r5c_02bbaa_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od4_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r5c_02bbaa_od4_g0 :
    OnRect 82818 82825 223840 223856 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5c_02bbaa_alpha 48 1 4
        3131 512 3139 512) :=
  b6r5c_02bbaa_gOddSeg 4 3131 512 (by decide) 3139 512 (by decide)
    b6r5c_02bbaa_od4_g0_boxes rfl b6r5c_02bbaa_od4_g0_ok

private theorem b6r5c_02bbaa_od5_g0_0 :
    b6r5c_02bbaa_odBoxOk 5
      ⟨3375, 3377, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od5_g0_1 :
    b6r5c_02bbaa_odBoxOk 5
      ⟨3377, 3379, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od5_g0_2 :
    b6r5c_02bbaa_odBoxOk 5
      ⟨3379, 3381, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od5_g0_3 :
    b6r5c_02bbaa_odBoxOk 5
      ⟨3381, 3383, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od5_g0_4 :
    b6r5c_02bbaa_odBoxOk 5
      ⟨3383, 3385, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od5_g0_5 :
    b6r5c_02bbaa_odBoxOk 5
      ⟨3385, 3387, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od5_g0_6 :
    b6r5c_02bbaa_odBoxOk 5
      ⟨3387, 3389, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od5_g0_7 :
    b6r5c_02bbaa_odBoxOk 5
      ⟨3389, 3391, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od5_g0_8 :
    b6r5c_02bbaa_odBoxOk 5
      ⟨3391, 3393, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od5_g0_9 :
    b6r5c_02bbaa_odBoxOk 5
      ⟨3393, 3395, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od5_g0_10 :
    b6r5c_02bbaa_odBoxOk 5
      ⟨3395, 3397, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od5_g0_11 :
    b6r5c_02bbaa_odBoxOk 5
      ⟨3397, 3399, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od5_g0_12 :
    b6r5c_02bbaa_odBoxOk 5
      ⟨3399, 3401, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od5_g0_13 :
    b6r5c_02bbaa_odBoxOk 5
      ⟨3401, 3403, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od5_g0_14 :
    b6r5c_02bbaa_odBoxOk 5
      ⟨3403, 3405, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od5_g0_15 :
    b6r5c_02bbaa_odBoxOk 5
      ⟨3405, 3407, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r5c_02bbaa_od5_g0_boxes : List OddFastBox :=
  [⟨3375, 3377, 512, 48, 15, 1, false⟩, ⟨3377, 3379, 512, 48, 16, 1, false⟩,
   ⟨3379, 3381, 512, 48, 16, 1, false⟩, ⟨3381, 3383, 512, 48, 16, 1, false⟩,
   ⟨3383, 3385, 512, 48, 16, 1, false⟩, ⟨3385, 3387, 512, 48, 16, 1, false⟩,
   ⟨3387, 3389, 512, 48, 16, 1, false⟩, ⟨3389, 3391, 512, 48, 16, 1, false⟩,
   ⟨3391, 3393, 512, 48, 16, 1, false⟩, ⟨3393, 3395, 512, 48, 16, 1, false⟩,
   ⟨3395, 3397, 512, 48, 16, 1, false⟩, ⟨3397, 3399, 512, 48, 16, 1, false⟩,
   ⟨3399, 3401, 512, 48, 16, 1, false⟩, ⟨3401, 3403, 512, 48, 15, 1, false⟩,
   ⟨3403, 3405, 512, 48, 15, 1, false⟩, ⟨3405, 3407, 512, 48, 15, 1, false⟩]
private theorem b6r5c_02bbaa_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 5 48 1 3407 512 3375 512 b6r5c_02bbaa_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od5_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6r5c_02bbaa_od5_g0 :
    OnRect 82818 82825 223840 223856 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5c_02bbaa_alpha 48 1 5
        3375 512 3407 512) :=
  b6r5c_02bbaa_gOddSeg 5 3375 512 (by decide) 3407 512 (by decide)
    b6r5c_02bbaa_od5_g0_boxes rfl b6r5c_02bbaa_od5_g0_ok

private theorem b6r5c_02bbaa_od6_g0_0 :
    b6r5c_02bbaa_odBoxOk 6
      ⟨8141, 8145, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od6_g0_1 :
    b6r5c_02bbaa_odBoxOk 6
      ⟨8145, 8149, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od6_g0_2 :
    b6r5c_02bbaa_odBoxOk 6
      ⟨8149, 8153, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od6_g0_3 :
    b6r5c_02bbaa_odBoxOk 6
      ⟨8153, 8157, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r5c_02bbaa_od6_g0_boxes : List OddFastBox :=
  [⟨8141, 8145, 1024, 47, 14, 1, false⟩, ⟨8145, 8149, 1024, 47, 14, 1, false⟩,
   ⟨8149, 8153, 1024, 47, 14, 1, false⟩, ⟨8153, 8157, 1024, 47, 13, 1, false⟩]
private theorem b6r5c_02bbaa_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 6 48 1 8157 1024 8141 1024 b6r5c_02bbaa_od6_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r5c_02bbaa_od6_g0 :
    OnRect 82818 82825 223840 223856 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5c_02bbaa_alpha 48 1 6
        8141 1024 8157 1024) :=
  b6r5c_02bbaa_gOddSeg 6 8141 1024 (by decide) 8157 1024 (by decide)
    b6r5c_02bbaa_od6_g0_boxes rfl b6r5c_02bbaa_od6_g0_ok

private theorem b6r5c_02bbaa_od8_g0_0 :
    b6r5c_02bbaa_odBoxOk 8
      ⟨10377, 10385, 1024, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od8_g0_1 :
    b6r5c_02bbaa_odBoxOk 8
      ⟨10385, 10393, 1024, 38, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r5c_02bbaa_od8_g0_boxes : List OddFastBox :=
  [⟨10377, 10385, 1024, 38, 14, 1, false⟩, ⟨10385, 10393, 1024, 38, 14, 1, false⟩]
private theorem b6r5c_02bbaa_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 8 48 1 10393 1024 10377 1024 b6r5c_02bbaa_od8_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5c_02bbaa_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r5c_02bbaa_od8_g0 :
    OnRect 82818 82825 223840 223856 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5c_02bbaa_alpha 48 1 8
        10377 1024 10393 1024) :=
  b6r5c_02bbaa_gOddSeg 8 10377 1024 (by decide) 10393 1024 (by decide)
    b6r5c_02bbaa_od8_g0_boxes rfl b6r5c_02bbaa_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
