/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S107bbCore

/-!
# Tile-level gap boxes for `b6s1_07bb` (windows the parent `pcp074` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6s1_07bb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6s1_07bb_m11 b6s1_07bb_m12 b6s1_07bb_m22
      b6s1_07bb_m11Col b6s1_07bb_m12Col b6s1_07bb_m22Col
      b6s1_07bb_hsI b6s1_07bb_hσI b6s1_07bb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20729 20736 55740 55760 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6s1_07bb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6s1_07bb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6s1_07bb_m11 b6s1_07bb_m12 b6s1_07bb_m22
    b6s1_07bb_m11Col b6s1_07bb_m12Col b6s1_07bb_m22Col
    (by decide) (by decide) (by decide) b6s1_07bb_mat_ok
    b6s1_07bb_m11Col_ok b6s1_07bb_m12Col_ok b6s1_07bb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6s1_07bb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6s1_07bb_pPos b6s1_07bb_pNeg
      b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20729 20736 55740 55760 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s1_07bb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6s1_07bb_δ0I.Mem s35_scale
      (((55740 + 55760 - (20729 + 20736) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6s1_07bb_hδI.Mem s35_scale
      (((55760 - 55740 + (20736 - 20729) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6s1_07bb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6s1_07bb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6s1_07bb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6s1_07bb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6s1_07bb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6s1_07bb_psi_ok
    b6s1_07bb_pPosCol_ok b6s1_07bb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6s1_07bb_od0_g0_0 :
    b6s1_07bb_odBoxOk 0
      ⟨384, 385, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od0_g0_1 :
    b6s1_07bb_odBoxOk 0
      ⟨385, 386, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def b6s1_07bb_od0_g0_boxes : List OddFastBox :=
  [⟨384, 385, 128, 45, 14, 1, false⟩, ⟨385, 386, 128, 45, 11, 1, false⟩]
private theorem b6s1_07bb_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 0 48 1 386 128 384 128 b6s1_07bb_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6s1_07bb_od0_g0 :
    OnRect 20729 20736 55740 55760 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s1_07bb_alpha 48 1 0
        384 128 386 128) :=
  b6s1_07bb_gOddSeg 0 384 128 (by decide) 386 128 (by decide)
    b6s1_07bb_od0_g0_boxes rfl b6s1_07bb_od0_g0_ok

private theorem b6s1_07bb_od1_g0_0 :
    b6s1_07bb_odBoxOk 1
      ⟨256, 257, 128, 46, 18, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od1_g0_1 :
    b6s1_07bb_odBoxOk 1
      ⟨257, 258, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private def b6s1_07bb_od1_g0_boxes : List OddFastBox :=
  [⟨256, 257, 128, 46, 18, 1, true⟩, ⟨257, 258, 128, 46, 10, 1, true⟩]
private theorem b6s1_07bb_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 1 48 1 258 128 256 128 b6s1_07bb_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od1_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6s1_07bb_od1_g0 :
    OnRect 20729 20736 55740 55760 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s1_07bb_alpha 48 1 1
        256 128 258 128) :=
  b6s1_07bb_gOddSeg 1 256 128 (by decide) 258 128 (by decide)
    b6s1_07bb_od1_g0_boxes rfl b6s1_07bb_od1_g0_ok

private theorem b6s1_07bb_od2_g0_0 :
    b6s1_07bb_odBoxOk 2
      ⟨2037, 2043, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_g0_1 :
    b6s1_07bb_odBoxOk 2
      ⟨2043, 2049, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_g0_2 :
    b6s1_07bb_odBoxOk 2
      ⟨2049, 2055, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_g0_3 :
    b6s1_07bb_odBoxOk 2
      ⟨2055, 2061, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_g0_4 :
    b6s1_07bb_odBoxOk 2
      ⟨2061, 2067, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_g0_5 :
    b6s1_07bb_odBoxOk 2
      ⟨2067, 2073, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_g0_6 :
    b6s1_07bb_odBoxOk 2
      ⟨2073, 2079, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_g0_7 :
    b6s1_07bb_odBoxOk 2
      ⟨2079, 2085, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_g0_8 :
    b6s1_07bb_odBoxOk 2
      ⟨2085, 2091, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_g0_9 :
    b6s1_07bb_odBoxOk 2
      ⟨2091, 2097, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_g0_10 :
    b6s1_07bb_odBoxOk 2
      ⟨2097, 2103, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_g0_11 :
    b6s1_07bb_odBoxOk 2
      ⟨2103, 2109, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_g0_12 :
    b6s1_07bb_odBoxOk 2
      ⟨2109, 2115, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_g0_13 :
    b6s1_07bb_odBoxOk 2
      ⟨2115, 2121, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_g0_14 :
    b6s1_07bb_odBoxOk 2
      ⟨2121, 2127, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_g0_15 :
    b6s1_07bb_odBoxOk 2
      ⟨2127, 2133, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def b6s1_07bb_od2_g0_boxes : List OddFastBox :=
  [⟨2037, 2043, 512, 45, 14, 1, false⟩, ⟨2043, 2049, 512, 45, 14, 1, false⟩,
   ⟨2049, 2055, 512, 44, 14, 1, false⟩, ⟨2055, 2061, 512, 44, 15, 1, false⟩,
   ⟨2061, 2067, 512, 44, 15, 1, false⟩, ⟨2067, 2073, 512, 44, 15, 1, false⟩,
   ⟨2073, 2079, 512, 44, 15, 1, false⟩, ⟨2079, 2085, 512, 44, 15, 1, false⟩,
   ⟨2085, 2091, 512, 44, 15, 1, false⟩, ⟨2091, 2097, 512, 44, 15, 1, false⟩,
   ⟨2097, 2103, 512, 44, 14, 1, false⟩, ⟨2103, 2109, 512, 44, 14, 1, false⟩,
   ⟨2109, 2115, 512, 44, 14, 1, false⟩, ⟨2115, 2121, 512, 44, 14, 1, false⟩,
   ⟨2121, 2127, 512, 44, 13, 1, false⟩, ⟨2127, 2133, 512, 44, 13, 1, false⟩]
private theorem b6s1_07bb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 2 48 1 2133 512 2037 512 b6s1_07bb_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od2_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6s1_07bb_od2_g0 :
    OnRect 20729 20736 55740 55760 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s1_07bb_alpha 48 1 2
        2037 512 2133 512) :=
  b6s1_07bb_gOddSeg 2 2037 512 (by decide) 2133 512 (by decide)
    b6s1_07bb_od2_g0_boxes rfl b6s1_07bb_od2_g0_ok

private theorem b6s1_07bb_od3_g0_0 :
    b6s1_07bb_odBoxOk 3
      ⟨4651, 4661, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_1 :
    b6s1_07bb_odBoxOk 3
      ⟨4661, 4671, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_2 :
    b6s1_07bb_odBoxOk 3
      ⟨4671, 4676, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_3 :
    b6s1_07bb_odBoxOk 3
      ⟨4676, 4681, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_4 :
    b6s1_07bb_odBoxOk 3
      ⟨4681, 4686, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_5 :
    b6s1_07bb_odBoxOk 3
      ⟨4686, 4691, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_6 :
    b6s1_07bb_odBoxOk 3
      ⟨4691, 4696, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_7 :
    b6s1_07bb_odBoxOk 3
      ⟨4696, 4701, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_8 :
    b6s1_07bb_odBoxOk 3
      ⟨4701, 4706, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_9 :
    b6s1_07bb_odBoxOk 3
      ⟨4706, 4711, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_10 :
    b6s1_07bb_odBoxOk 3
      ⟨4711, 4716, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_11 :
    b6s1_07bb_odBoxOk 3
      ⟨4716, 4721, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_12 :
    b6s1_07bb_odBoxOk 3
      ⟨4721, 4726, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_13 :
    b6s1_07bb_odBoxOk 3
      ⟨4726, 4731, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_14 :
    b6s1_07bb_odBoxOk 3
      ⟨4731, 4736, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_15 :
    b6s1_07bb_odBoxOk 3
      ⟨4736, 4741, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_16 :
    b6s1_07bb_odBoxOk 3
      ⟨4741, 4746, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_17 :
    b6s1_07bb_odBoxOk 3
      ⟨4746, 4751, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_18 :
    b6s1_07bb_odBoxOk 3
      ⟨4751, 4756, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_19 :
    b6s1_07bb_odBoxOk 3
      ⟨4756, 4761, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_20 :
    b6s1_07bb_odBoxOk 3
      ⟨4761, 4771, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_21 :
    b6s1_07bb_odBoxOk 3
      ⟨4771, 4781, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_22 :
    b6s1_07bb_odBoxOk 3
      ⟨4781, 4791, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_23 :
    b6s1_07bb_odBoxOk 3
      ⟨4791, 4801, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od3_g0_24 :
    b6s1_07bb_odBoxOk 3
      ⟨4801, 4811, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private def b6s1_07bb_od3_g0_boxes : List OddFastBox :=
  [⟨4651, 4661, 1024, 44, 15, 1, false⟩, ⟨4661, 4671, 1024, 44, 16, 1, false⟩,
   ⟨4671, 4676, 1024, 50, 14, 1, false⟩, ⟨4676, 4681, 1024, 50, 14, 1, false⟩,
   ⟨4681, 4686, 1024, 50, 14, 1, false⟩, ⟨4686, 4691, 1024, 50, 14, 1, false⟩,
   ⟨4691, 4696, 1024, 50, 14, 1, false⟩, ⟨4696, 4701, 1024, 50, 14, 1, false⟩,
   ⟨4701, 4706, 1024, 50, 14, 1, false⟩, ⟨4706, 4711, 1024, 50, 14, 1, false⟩,
   ⟨4711, 4716, 1024, 50, 14, 1, false⟩, ⟨4716, 4721, 1024, 50, 14, 1, false⟩,
   ⟨4721, 4726, 1024, 50, 14, 1, false⟩, ⟨4726, 4731, 1024, 50, 14, 1, false⟩,
   ⟨4731, 4736, 1024, 50, 14, 1, false⟩, ⟨4736, 4741, 1024, 50, 14, 1, false⟩,
   ⟨4741, 4746, 1024, 50, 14, 1, false⟩, ⟨4746, 4751, 1024, 50, 14, 1, false⟩,
   ⟨4751, 4756, 1024, 50, 14, 1, false⟩, ⟨4756, 4761, 1024, 50, 14, 1, false⟩,
   ⟨4761, 4771, 1024, 44, 16, 1, false⟩, ⟨4771, 4781, 1024, 44, 16, 1, false⟩,
   ⟨4781, 4791, 1024, 44, 15, 1, false⟩, ⟨4791, 4801, 1024, 44, 14, 1, false⟩,
   ⟨4801, 4811, 1024, 44, 14, 1, false⟩]
private theorem b6s1_07bb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 3 48 1 4811 1024 4651 1024 b6s1_07bb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od3_g0_24 <|
  checkOddSegFast_nil (by decide)

private theorem b6s1_07bb_od3_g0 :
    OnRect 20729 20736 55740 55760 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s1_07bb_alpha 48 1 3
        4651 1024 4811 1024) :=
  b6s1_07bb_gOddSeg 3 4651 1024 (by decide) 4811 1024 (by decide)
    b6s1_07bb_od3_g0_boxes rfl b6s1_07bb_od3_g0_ok

private theorem b6s1_07bb_od4_g0_0 :
    b6s1_07bb_odBoxOk 4
      ⟨6261, 6267, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_g0_1 :
    b6s1_07bb_odBoxOk 4
      ⟨6267, 6273, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_g0_2 :
    b6s1_07bb_odBoxOk 4
      ⟨6273, 6276, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_g0_3 :
    b6s1_07bb_odBoxOk 4
      ⟨12552, 12555, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_g0_4 :
    b6s1_07bb_odBoxOk 4
      ⟨12555, 12558, 2048, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_g0_5 :
    b6s1_07bb_odBoxOk 4
      ⟨12558, 12561, 2048, 48, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_g0_6 :
    b6s1_07bb_odBoxOk 4
      ⟨12561, 12564, 2048, 48, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_g0_7 :
    b6s1_07bb_odBoxOk 4
      ⟨12564, 12567, 2048, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_g0_8 :
    b6s1_07bb_odBoxOk 4
      ⟨12567, 12573, 2048, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_g0_9 :
    b6s1_07bb_odBoxOk 4
      ⟨12573, 12579, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_g0_10 :
    b6s1_07bb_odBoxOk 4
      ⟨12579, 12591, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_g0_11 :
    b6s1_07bb_odBoxOk 4
      ⟨12591, 12603, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_g0_12 :
    b6s1_07bb_odBoxOk 4
      ⟨12603, 12618, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private def b6s1_07bb_od4_g0_boxes : List OddFastBox :=
  [⟨6261, 6267, 1024, 48, 14, 1, false⟩, ⟨6267, 6273, 1024, 48, 15, 1, false⟩,
   ⟨6273, 6276, 1024, 48, 15, 1, false⟩, ⟨12552, 12555, 2048, 48, 15, 1, false⟩,
   ⟨12555, 12558, 2048, 48, 17, 1, false⟩, ⟨12558, 12561, 2048, 48, 18, 1, false⟩,
   ⟨12561, 12564, 2048, 48, 19, 1, false⟩, ⟨12564, 12567, 2048, 48, 17, 1, false⟩,
   ⟨12567, 12573, 2048, 48, 17, 1, false⟩, ⟨12573, 12579, 2048, 48, 15, 1, false⟩,
   ⟨12579, 12591, 2048, 48, 15, 1, false⟩, ⟨12591, 12603, 2048, 48, 13, 1, false⟩,
   ⟨12603, 12618, 2048, 48, 13, 1, false⟩]
private theorem b6s1_07bb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 4 48 1 12618 2048 6261 1024 b6s1_07bb_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od4_g0_12 <|
  checkOddSegFast_nil (by decide)

private theorem b6s1_07bb_od4_g0 :
    OnRect 20729 20736 55740 55760 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s1_07bb_alpha 48 1 4
        6261 1024 12618 2048) :=
  b6s1_07bb_gOddSeg 4 6261 1024 (by decide) 12618 2048 (by decide)
    b6s1_07bb_od4_g0_boxes rfl b6s1_07bb_od4_g0_ok

private theorem b6s1_07bb_od5_g0_0 :
    b6s1_07bb_odBoxOk 5
      ⟨7073, 7081, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od5_g0_1 :
    b6s1_07bb_odBoxOk 5
      ⟨7081, 7089, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od5_g0_2 :
    b6s1_07bb_odBoxOk 5
      ⟨7089, 7097, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od5_g0_3 :
    b6s1_07bb_odBoxOk 5
      ⟨7097, 7105, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od5_g0_4 :
    b6s1_07bb_odBoxOk 5
      ⟨7105, 7113, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od5_g0_5 :
    b6s1_07bb_odBoxOk 5
      ⟨7113, 7121, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od5_g0_6 :
    b6s1_07bb_odBoxOk 5
      ⟨7121, 7129, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od5_g0_7 :
    b6s1_07bb_odBoxOk 5
      ⟨7129, 7137, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def b6s1_07bb_od5_g0_boxes : List OddFastBox :=
  [⟨7073, 7081, 1024, 42, 13, 1, false⟩, ⟨7081, 7089, 1024, 42, 14, 1, false⟩,
   ⟨7089, 7097, 1024, 42, 14, 1, false⟩, ⟨7097, 7105, 1024, 42, 14, 1, false⟩,
   ⟨7105, 7113, 1024, 42, 14, 1, false⟩, ⟨7113, 7121, 1024, 42, 14, 1, false⟩,
   ⟨7121, 7129, 1024, 42, 14, 1, false⟩, ⟨7129, 7137, 1024, 42, 14, 1, false⟩]
private theorem b6s1_07bb_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 5 48 1 7137 1024 7073 1024 b6s1_07bb_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_07bb_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6s1_07bb_od5_g0 :
    OnRect 20729 20736 55740 55760 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s1_07bb_alpha 48 1 5
        7073 1024 7137 1024) :=
  b6s1_07bb_gOddSeg 5 7073 1024 (by decide) 7137 1024 (by decide)
    b6s1_07bb_od5_g0_boxes rfl b6s1_07bb_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
