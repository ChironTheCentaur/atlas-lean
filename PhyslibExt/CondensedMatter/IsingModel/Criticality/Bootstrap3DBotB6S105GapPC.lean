/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S105Core

/-!
# Tile-level gap boxes for `b6s1_05` (windows the parent `pcp074` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6s1_05_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6s1_05_m11 b6s1_05_m12 b6s1_05_m22
      b6s1_05_m11Col b6s1_05_m12Col b6s1_05_m22Col
      b6s1_05_hsI b6s1_05_hσI b6s1_05_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5177 5184 13925 13930 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6s1_05_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6s1_05_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6s1_05_m11 b6s1_05_m12 b6s1_05_m22
    b6s1_05_m11Col b6s1_05_m12Col b6s1_05_m22Col
    (by decide) (by decide) (by decide) b6s1_05_mat_ok
    b6s1_05_m11Col_ok b6s1_05_m12Col_ok b6s1_05_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6s1_05_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6s1_05_pPos b6s1_05_pNeg
      b6s1_05_pPosCol b6s1_05_pNegCol
      5177 5184 13925 13930 10000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5177 5184 13925 13930 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s1_05_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6s1_05_δ0I.Mem s35_scale
      (((13925 + 13930 - (5177 + 5184) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6s1_05_hδI.Mem s35_scale
      (((13930 - 13925 + (5184 - 5177) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6s1_05_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6s1_05_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6s1_05_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6s1_05_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6s1_05_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6s1_05_psi_ok
    b6s1_05_pPosCol_ok b6s1_05_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6s1_05_od0_g0_0 :
    b6s1_05_odBoxOk 0
      ⟨384, 385, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od0_g0_1 :
    b6s1_05_odBoxOk 0
      ⟨385, 386, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def b6s1_05_od0_g0_boxes : List OddFastBox :=
  [⟨384, 385, 128, 45, 17, 1, false⟩, ⟨385, 386, 128, 45, 11, 1, false⟩]
private theorem b6s1_05_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s1_05_pPos b6s1_05_pNeg b6s1_05_pPosCol b6s1_05_pNegCol
      5177 5184 13925 13930 10000 0 48 1 386 128 384 128 b6s1_05_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6s1_05_od0_g0 :
    OnRect 5177 5184 13925 13930 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s1_05_alpha 48 1 0
        384 128 386 128) :=
  b6s1_05_gOddSeg 0 384 128 (by decide) 386 128 (by decide)
    b6s1_05_od0_g0_boxes rfl b6s1_05_od0_g0_ok

private theorem b6s1_05_od1_g0_0 :
    b6s1_05_odBoxOk 1
      ⟨512, 513, 256, 52, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od1_g0_1 :
    b6s1_05_odBoxOk 1
      ⟨513, 515, 256, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od1_g0_2 :
    b6s1_05_odBoxOk 1
      ⟨515, 516, 256, 52, 9, 1, true⟩ = true := by
  decide +kernel
private def b6s1_05_od1_g0_boxes : List OddFastBox :=
  [⟨512, 513, 256, 52, 16, 4, true⟩, ⟨513, 515, 256, 46, 11, 1, true⟩,
   ⟨515, 516, 256, 52, 9, 1, true⟩]
private theorem b6s1_05_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s1_05_pPos b6s1_05_pNeg b6s1_05_pPosCol b6s1_05_pNegCol
      5177 5184 13925 13930 10000 1 48 1 516 256 512 256 b6s1_05_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od1_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem b6s1_05_od1_g0 :
    OnRect 5177 5184 13925 13930 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s1_05_alpha 48 1 1
        512 256 516 256) :=
  b6s1_05_gOddSeg 1 512 256 (by decide) 516 256 (by decide)
    b6s1_05_od1_g0_boxes rfl b6s1_05_od1_g0_ok

private theorem b6s1_05_od2_g0_0 :
    b6s1_05_odBoxOk 2
      ⟨2037, 2043, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_1 :
    b6s1_05_odBoxOk 2
      ⟨2043, 2049, 512, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_2 :
    b6s1_05_odBoxOk 2
      ⟨2049, 2052, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_3 :
    b6s1_05_odBoxOk 2
      ⟨2052, 2055, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_4 :
    b6s1_05_odBoxOk 2
      ⟨2055, 2058, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_5 :
    b6s1_05_odBoxOk 2
      ⟨2058, 2061, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_6 :
    b6s1_05_odBoxOk 2
      ⟨2061, 2064, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_7 :
    b6s1_05_odBoxOk 2
      ⟨2064, 2067, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_8 :
    b6s1_05_odBoxOk 2
      ⟨2067, 2070, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_9 :
    b6s1_05_odBoxOk 2
      ⟨2070, 2073, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_10 :
    b6s1_05_odBoxOk 2
      ⟨2073, 2076, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_11 :
    b6s1_05_odBoxOk 2
      ⟨2076, 2079, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_12 :
    b6s1_05_odBoxOk 2
      ⟨2079, 2082, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_13 :
    b6s1_05_odBoxOk 2
      ⟨2082, 2085, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_14 :
    b6s1_05_odBoxOk 2
      ⟨2085, 2088, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_15 :
    b6s1_05_odBoxOk 2
      ⟨2088, 2091, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_16 :
    b6s1_05_odBoxOk 2
      ⟨2091, 2094, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_17 :
    b6s1_05_odBoxOk 2
      ⟨2094, 2097, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_18 :
    b6s1_05_odBoxOk 2
      ⟨2097, 2100, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_19 :
    b6s1_05_odBoxOk 2
      ⟨2100, 2103, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_20 :
    b6s1_05_odBoxOk 2
      ⟨2103, 2106, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_21 :
    b6s1_05_odBoxOk 2
      ⟨2106, 2109, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_22 :
    b6s1_05_odBoxOk 2
      ⟨2109, 2115, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_23 :
    b6s1_05_odBoxOk 2
      ⟨2115, 2121, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_24 :
    b6s1_05_odBoxOk 2
      ⟨2121, 2127, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od2_g0_25 :
    b6s1_05_odBoxOk 2
      ⟨2127, 2133, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private def b6s1_05_od2_g0_boxes : List OddFastBox :=
  [⟨2037, 2043, 512, 45, 15, 1, false⟩, ⟨2043, 2049, 512, 45, 17, 1, false⟩,
   ⟨2049, 2052, 512, 50, 14, 1, false⟩, ⟨2052, 2055, 512, 50, 15, 1, false⟩,
   ⟨2055, 2058, 512, 50, 15, 1, false⟩, ⟨2058, 2061, 512, 50, 15, 1, false⟩,
   ⟨2061, 2064, 512, 50, 15, 1, false⟩, ⟨2064, 2067, 512, 50, 15, 1, false⟩,
   ⟨2067, 2070, 512, 50, 15, 1, false⟩, ⟨2070, 2073, 512, 50, 15, 1, false⟩,
   ⟨2073, 2076, 512, 50, 15, 1, false⟩, ⟨2076, 2079, 512, 50, 15, 1, false⟩,
   ⟨2079, 2082, 512, 50, 15, 1, false⟩, ⟨2082, 2085, 512, 50, 15, 1, false⟩,
   ⟨2085, 2088, 512, 50, 15, 1, false⟩, ⟨2088, 2091, 512, 50, 15, 1, false⟩,
   ⟨2091, 2094, 512, 50, 15, 1, false⟩, ⟨2094, 2097, 512, 50, 15, 1, false⟩,
   ⟨2097, 2100, 512, 50, 15, 1, false⟩, ⟨2100, 2103, 512, 50, 15, 1, false⟩,
   ⟨2103, 2106, 512, 50, 14, 1, false⟩, ⟨2106, 2109, 512, 50, 14, 1, false⟩,
   ⟨2109, 2115, 512, 44, 16, 1, false⟩, ⟨2115, 2121, 512, 44, 15, 1, false⟩,
   ⟨2121, 2127, 512, 44, 15, 1, false⟩, ⟨2127, 2133, 512, 44, 15, 1, false⟩]
private theorem b6s1_05_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s1_05_pPos b6s1_05_pNeg b6s1_05_pPosCol b6s1_05_pNegCol
      5177 5184 13925 13930 10000 2 48 1 2133 512 2037 512 b6s1_05_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od2_g0_25 <|
  checkOddSegFast_nil (by decide)

private theorem b6s1_05_od2_g0 :
    OnRect 5177 5184 13925 13930 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s1_05_alpha 48 1 2
        2037 512 2133 512) :=
  b6s1_05_gOddSeg 2 2037 512 (by decide) 2133 512 (by decide)
    b6s1_05_od2_g0_boxes rfl b6s1_05_od2_g0_ok

private theorem b6s1_05_od3_g0_0 :
    b6s1_05_odBoxOk 3
      ⟨4651, 4656, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_1 :
    b6s1_05_odBoxOk 3
      ⟨4656, 4661, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_2 :
    b6s1_05_odBoxOk 3
      ⟨4661, 4666, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_3 :
    b6s1_05_odBoxOk 3
      ⟨4666, 4671, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_4 :
    b6s1_05_odBoxOk 3
      ⟨4671, 4676, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_5 :
    b6s1_05_odBoxOk 3
      ⟨4676, 4681, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_6 :
    b6s1_05_odBoxOk 3
      ⟨4681, 4686, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_7 :
    b6s1_05_odBoxOk 3
      ⟨4686, 4691, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_8 :
    b6s1_05_odBoxOk 3
      ⟨4691, 4696, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_9 :
    b6s1_05_odBoxOk 3
      ⟨4696, 4701, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_10 :
    b6s1_05_odBoxOk 3
      ⟨9402, 9407, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_11 :
    b6s1_05_odBoxOk 3
      ⟨9407, 9412, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_12 :
    b6s1_05_odBoxOk 3
      ⟨9412, 9417, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_13 :
    b6s1_05_odBoxOk 3
      ⟨9417, 9422, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_14 :
    b6s1_05_odBoxOk 3
      ⟨9422, 9427, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_15 :
    b6s1_05_odBoxOk 3
      ⟨9427, 9432, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_16 :
    b6s1_05_odBoxOk 3
      ⟨9432, 9437, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_17 :
    b6s1_05_odBoxOk 3
      ⟨9437, 9442, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_18 :
    b6s1_05_odBoxOk 3
      ⟨9442, 9447, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_19 :
    b6s1_05_odBoxOk 3
      ⟨9447, 9452, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_20 :
    b6s1_05_odBoxOk 3
      ⟨9452, 9457, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_21 :
    b6s1_05_odBoxOk 3
      ⟨9457, 9462, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_22 :
    b6s1_05_odBoxOk 3
      ⟨9462, 9467, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_23 :
    b6s1_05_odBoxOk 3
      ⟨9467, 9477, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_24 :
    b6s1_05_odBoxOk 3
      ⟨9477, 9487, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_25 :
    b6s1_05_odBoxOk 3
      ⟨9487, 9497, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_26 :
    b6s1_05_odBoxOk 3
      ⟨9497, 9507, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_27 :
    b6s1_05_odBoxOk 3
      ⟨9507, 9517, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_28 :
    b6s1_05_odBoxOk 3
      ⟨9517, 9527, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_29 :
    b6s1_05_odBoxOk 3
      ⟨9527, 9537, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_30 :
    b6s1_05_odBoxOk 3
      ⟨9537, 9547, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_31 :
    b6s1_05_odBoxOk 3
      ⟨9547, 9557, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_32 :
    b6s1_05_odBoxOk 3
      ⟨9557, 9567, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_33 :
    b6s1_05_odBoxOk 3
      ⟨9567, 9587, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_34 :
    b6s1_05_odBoxOk 3
      ⟨19174, 19209, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_g0_35 :
    b6s1_05_odBoxOk 3
      ⟨19209, 19244, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private def b6s1_05_od3_g0_boxes : List OddFastBox :=
  [⟨4651, 4656, 1024, 50, 14, 1, false⟩, ⟨4656, 4661, 1024, 50, 14, 1, false⟩,
   ⟨4661, 4666, 1024, 50, 14, 1, false⟩, ⟨4666, 4671, 1024, 50, 14, 1, false⟩,
   ⟨4671, 4676, 1024, 50, 15, 1, false⟩, ⟨4676, 4681, 1024, 50, 15, 1, false⟩,
   ⟨4681, 4686, 1024, 50, 15, 1, false⟩, ⟨4686, 4691, 1024, 50, 16, 1, false⟩,
   ⟨4691, 4696, 1024, 50, 16, 1, false⟩, ⟨4696, 4701, 1024, 50, 16, 1, false⟩,
   ⟨9402, 9407, 2048, 50, 16, 1, false⟩, ⟨9407, 9412, 2048, 50, 16, 1, false⟩,
   ⟨9412, 9417, 2048, 50, 16, 1, false⟩, ⟨9417, 9422, 2048, 50, 16, 1, false⟩,
   ⟨9422, 9427, 2048, 50, 16, 1, false⟩, ⟨9427, 9432, 2048, 50, 16, 1, false⟩,
   ⟨9432, 9437, 2048, 50, 16, 1, false⟩, ⟨9437, 9442, 2048, 50, 16, 1, false⟩,
   ⟨9442, 9447, 2048, 50, 16, 1, false⟩, ⟨9447, 9452, 2048, 50, 16, 1, false⟩,
   ⟨9452, 9457, 2048, 50, 16, 1, false⟩, ⟨9457, 9462, 2048, 50, 16, 1, false⟩,
   ⟨9462, 9467, 2048, 50, 16, 1, false⟩, ⟨9467, 9477, 2048, 50, 18, 1, false⟩,
   ⟨9477, 9487, 2048, 50, 16, 1, false⟩, ⟨9487, 9497, 2048, 50, 16, 1, false⟩,
   ⟨9497, 9507, 2048, 50, 16, 1, false⟩, ⟨9507, 9517, 2048, 50, 15, 1, false⟩,
   ⟨9517, 9527, 2048, 50, 15, 1, false⟩, ⟨9527, 9537, 2048, 50, 15, 1, false⟩,
   ⟨9537, 9547, 2048, 50, 14, 1, false⟩, ⟨9547, 9557, 2048, 50, 14, 1, false⟩,
   ⟨9557, 9567, 2048, 50, 14, 1, false⟩, ⟨9567, 9587, 2048, 44, 16, 1, false⟩,
   ⟨19174, 19209, 4096, 44, 14, 1, false⟩, ⟨19209, 19244, 4096, 44, 14, 1, false⟩]
private theorem b6s1_05_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s1_05_pPos b6s1_05_pNeg b6s1_05_pPosCol b6s1_05_pNegCol
      5177 5184 13925 13930 10000 3 48 1 19244 4096 4651 1024 b6s1_05_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od3_g0_35 <|
  checkOddSegFast_nil (by decide)

private theorem b6s1_05_od3_g0 :
    OnRect 5177 5184 13925 13930 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s1_05_alpha 48 1 3
        4651 1024 19244 4096) :=
  b6s1_05_gOddSeg 3 4651 1024 (by decide) 19244 4096 (by decide)
    b6s1_05_od3_g0_boxes rfl b6s1_05_od3_g0_ok

private theorem b6s1_05_od4_g0_0 :
    b6s1_05_odBoxOk 4
      ⟨6261, 6273, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od4_g0_1 :
    b6s1_05_odBoxOk 4
      ⟨6273, 6279, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od4_g0_2 :
    b6s1_05_odBoxOk 4
      ⟨6279, 6285, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od4_g0_3 :
    b6s1_05_odBoxOk 4
      ⟨6285, 6291, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od4_g0_4 :
    b6s1_05_odBoxOk 4
      ⟨6291, 6303, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od4_g0_5 :
    b6s1_05_odBoxOk 4
      ⟨6303, 6309, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private def b6s1_05_od4_g0_boxes : List OddFastBox :=
  [⟨6261, 6273, 1024, 42, 15, 1, false⟩, ⟨6273, 6279, 1024, 48, 13, 1, false⟩,
   ⟨6279, 6285, 1024, 48, 13, 1, false⟩, ⟨6285, 6291, 1024, 48, 13, 1, false⟩,
   ⟨6291, 6303, 1024, 42, 15, 1, false⟩, ⟨6303, 6309, 1024, 48, 13, 1, false⟩]
private theorem b6s1_05_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s1_05_pPos b6s1_05_pNeg b6s1_05_pPosCol b6s1_05_pNegCol
      5177 5184 13925 13930 10000 4 48 1 6309 1024 6261 1024 b6s1_05_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od4_g0_5 <|
  checkOddSegFast_nil (by decide)

private theorem b6s1_05_od4_g0 :
    OnRect 5177 5184 13925 13930 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s1_05_alpha 48 1 4
        6261 1024 6309 1024) :=
  b6s1_05_gOddSeg 4 6261 1024 (by decide) 6309 1024 (by decide)
    b6s1_05_od4_g0_boxes rfl b6s1_05_od4_g0_ok

private theorem b6s1_05_od5_g0_0 :
    b6s1_05_odBoxOk 5
      ⟨7073, 7081, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od5_g0_1 :
    b6s1_05_odBoxOk 5
      ⟨7081, 7089, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od5_g0_2 :
    b6s1_05_odBoxOk 5
      ⟨7089, 7097, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od5_g0_3 :
    b6s1_05_odBoxOk 5
      ⟨7097, 7105, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od5_g0_4 :
    b6s1_05_odBoxOk 5
      ⟨7105, 7113, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od5_g0_5 :
    b6s1_05_odBoxOk 5
      ⟨7113, 7121, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od5_g0_6 :
    b6s1_05_odBoxOk 5
      ⟨7121, 7129, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od5_g0_7 :
    b6s1_05_odBoxOk 5
      ⟨7129, 7137, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def b6s1_05_od5_g0_boxes : List OddFastBox :=
  [⟨7073, 7081, 1024, 42, 14, 1, false⟩, ⟨7081, 7089, 1024, 42, 15, 1, false⟩,
   ⟨7089, 7097, 1024, 42, 16, 1, false⟩, ⟨7097, 7105, 1024, 42, 16, 1, false⟩,
   ⟨7105, 7113, 1024, 42, 16, 1, false⟩, ⟨7113, 7121, 1024, 42, 16, 1, false⟩,
   ⟨7121, 7129, 1024, 42, 15, 1, false⟩, ⟨7129, 7137, 1024, 42, 14, 1, false⟩]
private theorem b6s1_05_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s1_05_pPos b6s1_05_pNeg b6s1_05_pPosCol b6s1_05_pNegCol
      5177 5184 13925 13930 10000 5 48 1 7137 1024 7073 1024 b6s1_05_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6s1_05_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6s1_05_od5_g0 :
    OnRect 5177 5184 13925 13930 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s1_05_alpha 48 1 5
        7073 1024 7137 1024) :=
  b6s1_05_gOddSeg 5 7073 1024 (by decide) 7137 1024 (by decide)
    b6s1_05_od5_g0_boxes rfl b6s1_05_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
