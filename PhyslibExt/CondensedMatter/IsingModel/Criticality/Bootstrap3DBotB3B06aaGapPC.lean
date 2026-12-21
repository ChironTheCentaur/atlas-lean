/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B06aaCore

/-!
# Tile-level gap boxes for `b3b_06aa` (windows the parent `pcp071` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b3b_06aa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b3b_06aa_m11 b3b_06aa_m12 b3b_06aa_m22
      b3b_06aa_m11Col b3b_06aa_m12Col b3b_06aa_m22Col
      b3b_06aa_hsI b3b_06aa_hσI b3b_06aa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5184 12960 12975 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3b_06aa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3b_06aa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b3b_06aa_m11 b3b_06aa_m12 b3b_06aa_m22
    b3b_06aa_m11Col b3b_06aa_m12Col b3b_06aa_m22Col
    (by decide) (by decide) (by decide) b3b_06aa_mat_ok
    b3b_06aa_m11Col_ok b3b_06aa_m12Col_ok b3b_06aa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b3b_06aa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b3b_06aa_pPos b3b_06aa_pNeg
      b3b_06aa_pPosCol b3b_06aa_pNegCol
      5170 5184 12960 12975 10000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5184 12960 12975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_06aa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b3b_06aa_δ0I.Mem s35_scale
      (((12960 + 12975 - (5170 + 5184) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b3b_06aa_hδI.Mem s35_scale
      (((12975 - 12960 + (5184 - 5170) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3b_06aa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3b_06aa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b3b_06aa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b3b_06aa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3b_06aa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b3b_06aa_psi_ok
    b3b_06aa_pPosCol_ok b3b_06aa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b3b_06aa_od0_g0_0 :
    b3b_06aa_odBoxOk 0
      ⟨192, 193, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def b3b_06aa_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 11, 1, false⟩]
private theorem b3b_06aa_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_06aa_pPos b3b_06aa_pNeg b3b_06aa_pPosCol b3b_06aa_pNegCol
      5170 5184 12960 12975 10000 0 48 1 193 64 192 64 b3b_06aa_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_06aa_od0_g0 :
    OnRect 5170 5184 12960 12975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_06aa_alpha 48 1 0
        192 64 193 64) :=
  b3b_06aa_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    b3b_06aa_od0_g0_boxes rfl b3b_06aa_od0_g0_ok

private theorem b3b_06aa_od1_g0_0 :
    b3b_06aa_odBoxOk 1
      ⟨128, 129, 64, 46, 13, 1, true⟩ = true := by
  decide +kernel
private def b3b_06aa_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 13, 1, true⟩]
private theorem b3b_06aa_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_06aa_pPos b3b_06aa_pNeg b3b_06aa_pPosCol b3b_06aa_pNegCol
      5170 5184 12960 12975 10000 1 48 1 129 64 128 64 b3b_06aa_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_06aa_od1_g0 :
    OnRect 5170 5184 12960 12975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_06aa_alpha 48 1 1
        128 64 129 64) :=
  b3b_06aa_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    b3b_06aa_od1_g0_boxes rfl b3b_06aa_od1_g0_ok

private theorem b3b_06aa_od2_g0_0 :
    b3b_06aa_odBoxOk 2
      ⟨428, 431, 128, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_1 :
    b3b_06aa_odBoxOk 2
      ⟨431, 434, 128, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_2 :
    b3b_06aa_odBoxOk 2
      ⟨434, 437, 128, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_3 :
    b3b_06aa_odBoxOk 2
      ⟨437, 440, 128, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_4 :
    b3b_06aa_odBoxOk 2
      ⟨880, 883, 256, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_5 :
    b3b_06aa_odBoxOk 2
      ⟨883, 886, 256, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_6 :
    b3b_06aa_odBoxOk 2
      ⟨886, 889, 256, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_7 :
    b3b_06aa_odBoxOk 2
      ⟨889, 892, 256, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_8 :
    b3b_06aa_odBoxOk 2
      ⟨892, 895, 256, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_9 :
    b3b_06aa_odBoxOk 2
      ⟨895, 898, 256, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_10 :
    b3b_06aa_odBoxOk 2
      ⟨1796, 1799, 512, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_11 :
    b3b_06aa_odBoxOk 2
      ⟨1799, 1802, 512, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_12 :
    b3b_06aa_odBoxOk 2
      ⟨901, 904, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_13 :
    b3b_06aa_odBoxOk 2
      ⟨904, 907, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_14 :
    b3b_06aa_odBoxOk 2
      ⟨907, 910, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_15 :
    b3b_06aa_odBoxOk 2
      ⟨910, 913, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_16 :
    b3b_06aa_odBoxOk 2
      ⟨913, 916, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_17 :
    b3b_06aa_odBoxOk 2
      ⟨916, 919, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_18 :
    b3b_06aa_odBoxOk 2
      ⟨919, 922, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_19 :
    b3b_06aa_odBoxOk 2
      ⟨461, 464, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_20 :
    b3b_06aa_odBoxOk 2
      ⟨464, 467, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_21 :
    b3b_06aa_odBoxOk 2
      ⟨467, 470, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_22 :
    b3b_06aa_odBoxOk 2
      ⟨470, 473, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g0_23 :
    b3b_06aa_odBoxOk 2
      ⟨473, 476, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private def b3b_06aa_od2_g0_boxes : List OddFastBox :=
  [⟨428, 431, 128, 45, 12, 1, true⟩, ⟨431, 434, 128, 45, 13, 1, true⟩,
   ⟨434, 437, 128, 45, 14, 1, true⟩, ⟨437, 440, 128, 45, 16, 4, true⟩,
   ⟨880, 883, 256, 45, 15, 1, true⟩, ⟨883, 886, 256, 45, 15, 1, true⟩,
   ⟨886, 889, 256, 45, 15, 4, true⟩, ⟨889, 892, 256, 45, 15, 4, true⟩,
   ⟨892, 895, 256, 45, 15, 4, true⟩, ⟨895, 898, 256, 45, 16, 1, true⟩,
   ⟨1796, 1799, 512, 51, 14, 1, false⟩, ⟨1799, 1802, 512, 51, 14, 1, false⟩,
   ⟨901, 904, 256, 45, 15, 1, false⟩, ⟨904, 907, 256, 45, 14, 1, false⟩,
   ⟨907, 910, 256, 45, 13, 1, false⟩, ⟨910, 913, 256, 45, 13, 1, false⟩,
   ⟨913, 916, 256, 45, 13, 1, false⟩, ⟨916, 919, 256, 45, 13, 1, false⟩,
   ⟨919, 922, 256, 45, 12, 1, false⟩, ⟨461, 464, 128, 45, 14, 1, false⟩,
   ⟨464, 467, 128, 45, 13, 1, false⟩, ⟨467, 470, 128, 45, 12, 1, false⟩,
   ⟨470, 473, 128, 45, 12, 1, false⟩, ⟨473, 476, 128, 45, 12, 1, false⟩]
private theorem b3b_06aa_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_06aa_pPos b3b_06aa_pNeg b3b_06aa_pPosCol b3b_06aa_pNegCol
      5170 5184 12960 12975 10000 2 48 1 476 128 428 128 b3b_06aa_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g0_23 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_06aa_od2_g0 :
    OnRect 5170 5184 12960 12975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_06aa_alpha 48 1 2
        428 128 476 128) :=
  b3b_06aa_gOddSeg 2 428 128 (by decide) 476 128 (by decide)
    b3b_06aa_od2_g0_boxes rfl b3b_06aa_od2_g0_ok

private theorem b3b_06aa_od2_g1_0 :
    b3b_06aa_odBoxOk 2
      ⟨4555, 4593, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g1_1 :
    b3b_06aa_odBoxOk 2
      ⟨4593, 4631, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g1_2 :
    b3b_06aa_odBoxOk 2
      ⟨4631, 4669, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g1_3 :
    b3b_06aa_odBoxOk 2
      ⟨4669, 4707, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g1_4 :
    b3b_06aa_odBoxOk 2
      ⟨4707, 4745, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g1_5 :
    b3b_06aa_odBoxOk 2
      ⟨4745, 4783, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g1_6 :
    b3b_06aa_odBoxOk 2
      ⟨4783, 4821, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od2_g1_7 :
    b3b_06aa_odBoxOk 2
      ⟨4821, 4859, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def b3b_06aa_od2_g1_boxes : List OddFastBox :=
  [⟨4555, 4593, 1024, 44, 12, 1, false⟩, ⟨4593, 4631, 1024, 44, 13, 1, false⟩,
   ⟨4631, 4669, 1024, 44, 13, 1, false⟩, ⟨4669, 4707, 1024, 44, 13, 1, false⟩,
   ⟨4707, 4745, 1024, 44, 13, 1, false⟩, ⟨4745, 4783, 1024, 44, 13, 1, false⟩,
   ⟨4783, 4821, 1024, 44, 13, 1, false⟩, ⟨4821, 4859, 1024, 44, 12, 1, false⟩]
private theorem b3b_06aa_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_06aa_pPos b3b_06aa_pNeg b3b_06aa_pPosCol b3b_06aa_pNegCol
      5170 5184 12960 12975 10000 2 48 1 4859 1024 4555 1024 b3b_06aa_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od2_g1_7 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_06aa_od2_g1 :
    OnRect 5170 5184 12960 12975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_06aa_alpha 48 1 2
        4555 1024 4859 1024) :=
  b3b_06aa_gOddSeg 2 4555 1024 (by decide) 4859 1024 (by decide)
    b3b_06aa_od2_g1_boxes rfl b3b_06aa_od2_g1_ok

private theorem b3b_06aa_od3_g0_0 :
    b3b_06aa_odBoxOk 3
      ⟨2209, 2225, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_1 :
    b3b_06aa_odBoxOk 3
      ⟨2225, 2241, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_2 :
    b3b_06aa_odBoxOk 3
      ⟨2241, 2257, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_3 :
    b3b_06aa_odBoxOk 3
      ⟨2257, 2273, 512, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_4 :
    b3b_06aa_odBoxOk 3
      ⟨2273, 2281, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_5 :
    b3b_06aa_odBoxOk 3
      ⟨2281, 2289, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_6 :
    b3b_06aa_odBoxOk 3
      ⟨2289, 2297, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_7 :
    b3b_06aa_odBoxOk 3
      ⟨2297, 2305, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_8 :
    b3b_06aa_odBoxOk 3
      ⟨2305, 2309, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_9 :
    b3b_06aa_odBoxOk 3
      ⟨2309, 2313, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_10 :
    b3b_06aa_odBoxOk 3
      ⟨2313, 2317, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_11 :
    b3b_06aa_odBoxOk 3
      ⟨2317, 2321, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_12 :
    b3b_06aa_odBoxOk 3
      ⟨2321, 2325, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_13 :
    b3b_06aa_odBoxOk 3
      ⟨2325, 2329, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_14 :
    b3b_06aa_odBoxOk 3
      ⟨2329, 2333, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_15 :
    b3b_06aa_odBoxOk 3
      ⟨2333, 2337, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_16 :
    b3b_06aa_odBoxOk 3
      ⟨2337, 2341, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_17 :
    b3b_06aa_odBoxOk 3
      ⟨2341, 2345, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_18 :
    b3b_06aa_odBoxOk 3
      ⟨2345, 2349, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_19 :
    b3b_06aa_odBoxOk 3
      ⟨2349, 2353, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_20 :
    b3b_06aa_odBoxOk 3
      ⟨2353, 2361, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_21 :
    b3b_06aa_odBoxOk 3
      ⟨2361, 2369, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_22 :
    b3b_06aa_odBoxOk 3
      ⟨2369, 2377, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_23 :
    b3b_06aa_odBoxOk 3
      ⟨2377, 2385, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_24 :
    b3b_06aa_odBoxOk 3
      ⟨2385, 2393, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_25 :
    b3b_06aa_odBoxOk 3
      ⟨2393, 2401, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_26 :
    b3b_06aa_odBoxOk 3
      ⟨2401, 2409, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_27 :
    b3b_06aa_odBoxOk 3
      ⟨2409, 2417, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_28 :
    b3b_06aa_odBoxOk 3
      ⟨2417, 2425, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_29 :
    b3b_06aa_odBoxOk 3
      ⟨2425, 2433, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_30 :
    b3b_06aa_odBoxOk 3
      ⟨2433, 2441, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_31 :
    b3b_06aa_odBoxOk 3
      ⟨2441, 2449, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_32 :
    b3b_06aa_odBoxOk 3
      ⟨2449, 2457, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_33 :
    b3b_06aa_odBoxOk 3
      ⟨2457, 2465, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_34 :
    b3b_06aa_odBoxOk 3
      ⟨2465, 2481, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_35 :
    b3b_06aa_odBoxOk 3
      ⟨2481, 2493, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06aa_od3_g0_36 :
    b3b_06aa_odBoxOk 3
      ⟨2493, 2505, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def b3b_06aa_od3_g0_boxes : List OddFastBox :=
  [⟨2209, 2225, 512, 44, 13, 1, true⟩, ⟨2225, 2241, 512, 44, 13, 1, true⟩,
   ⟨2241, 2257, 512, 44, 14, 1, true⟩, ⟨2257, 2273, 512, 44, 14, 4, true⟩,
   ⟨2273, 2281, 512, 44, 13, 1, true⟩, ⟨2281, 2289, 512, 44, 13, 1, true⟩,
   ⟨2289, 2297, 512, 44, 13, 1, true⟩, ⟨2297, 2305, 512, 44, 13, 1, true⟩,
   ⟨2305, 2309, 512, 44, 13, 1, false⟩, ⟨2309, 2313, 512, 44, 13, 1, false⟩,
   ⟨2313, 2317, 512, 44, 13, 1, false⟩, ⟨2317, 2321, 512, 44, 13, 1, false⟩,
   ⟨2321, 2325, 512, 44, 13, 1, false⟩, ⟨2325, 2329, 512, 44, 13, 1, false⟩,
   ⟨2329, 2333, 512, 44, 13, 1, false⟩, ⟨2333, 2337, 512, 44, 13, 1, false⟩,
   ⟨2337, 2341, 512, 44, 13, 1, false⟩, ⟨2341, 2345, 512, 44, 13, 1, false⟩,
   ⟨2345, 2349, 512, 44, 13, 1, false⟩, ⟨2349, 2353, 512, 44, 13, 1, false⟩,
   ⟨2353, 2361, 512, 44, 16, 1, false⟩, ⟨2361, 2369, 512, 44, 15, 1, false⟩,
   ⟨2369, 2377, 512, 44, 14, 1, false⟩, ⟨2377, 2385, 512, 44, 14, 1, false⟩,
   ⟨2385, 2393, 512, 44, 14, 1, false⟩, ⟨2393, 2401, 512, 44, 13, 1, false⟩,
   ⟨2401, 2409, 512, 44, 13, 1, false⟩, ⟨2409, 2417, 512, 44, 12, 1, false⟩,
   ⟨2417, 2425, 512, 44, 12, 1, false⟩, ⟨2425, 2433, 512, 44, 12, 1, false⟩,
   ⟨2433, 2441, 512, 44, 12, 1, false⟩, ⟨2441, 2449, 512, 44, 12, 1, false⟩,
   ⟨2449, 2457, 512, 44, 12, 1, false⟩, ⟨2457, 2465, 512, 44, 12, 1, false⟩,
   ⟨2465, 2481, 512, 44, 14, 1, false⟩, ⟨2481, 2493, 512, 44, 12, 1, false⟩,
   ⟨2493, 2505, 512, 44, 12, 1, false⟩]
private theorem b3b_06aa_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_06aa_pPos b3b_06aa_pNeg b3b_06aa_pPosCol b3b_06aa_pNegCol
      5170 5184 12960 12975 10000 3 48 1 2505 512 2209 512 b3b_06aa_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_06aa_od3_g0_36 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_06aa_od3_g0 :
    OnRect 5170 5184 12960 12975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_06aa_alpha 48 1 3
        2209 512 2505 512) :=
  b3b_06aa_gOddSeg 3 2209 512 (by decide) 2505 512 (by decide)
    b3b_06aa_od3_g0_boxes rfl b3b_06aa_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
