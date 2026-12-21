/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4CZ00Core

/-!
# Tile-level gap boxes for `b6r4cz_00` (windows the parent `pcp049` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r4cz_00_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 10347 10354 27980 27982 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r4cz_00_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r4cz_00_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
    b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
    (by decide) (by decide) (by decide) b6r4cz_00_mat_ok
    b6r4cz_00_m11Col_ok b6r4cz_00_m12Col_ok b6r4cz_00_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r4cz_00_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r4cz_00_pPos b6r4cz_00_pNeg
      b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 10347 10354 27980 27982 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4cz_00_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r4cz_00_δ0I.Mem s35_scale
      (((27980 + 27982 - (10347 + 10354) : ℤ) : ℝ) / ((2 * 20000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r4cz_00_hδI.Mem s35_scale
      (((27982 - 27980 + (10354 - 10347) : ℤ) : ℝ) / ((2 * 20000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r4cz_00_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r4cz_00_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r4cz_00_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r4cz_00_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r4cz_00_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r4cz_00_psi_ok
    b6r4cz_00_pPosCol_ok b6r4cz_00_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r4cz_00_ev2_g0_0 :
    b6r4cz_00_evBoxOk 2
      ⟨1536, 1537, 512, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev2_g0_1 :
    b6r4cz_00_evBoxOk 2
      ⟨1537, 1539, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev2_g0_2 :
    b6r4cz_00_evBoxOk 2
      ⟨1539, 1543, 512, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev2_g0_3 :
    b6r4cz_00_evBoxOk 2
      ⟨1543, 1544, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private def b6r4cz_00_ev2_g0_boxes : List EvenFastBox :=
  [⟨1536, 1537, 512, 27, 9, 1⟩, ⟨1537, 1539, 512, 27, 7, 1⟩, ⟨1539, 1543, 512, 23, 7, 1⟩,
   ⟨1543, 1544, 512, 27, 7, 1⟩]
private theorem b6r4cz_00_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      2 48 1 1544 512 1536 512 b6r4cz_00_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r4cz_00_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r4cz_00_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r4cz_00_ev2_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r4cz_00_ev2_g0_3 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r4cz_00_ev2_g0 :
    OnRect 10347 10354 27980 27982 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r4cz_00_alpha 48 1 2
        1536 512 1544 512) :=
  b6r4cz_00_gEvenSeg 2 1536 512 (by decide) 1544 512 (by decide)
    b6r4cz_00_ev2_g0_boxes rfl b6r4cz_00_ev2_g0_ok

private theorem b6r4cz_00_od0_g0_0 :
    b6r4cz_00_odBoxOk 0
      ⟨6439, 6447, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od0_g0_1 :
    b6r4cz_00_odBoxOk 0
      ⟨6447, 6455, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od0_g0_2 :
    b6r4cz_00_odBoxOk 0
      ⟨6455, 6463, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od0_g0_3 :
    b6r4cz_00_odBoxOk 0
      ⟨6463, 6471, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r4cz_00_od0_g0_boxes : List OddFastBox :=
  [⟨6439, 6447, 1024, 42, 15, 1, false⟩, ⟨6447, 6455, 1024, 42, 15, 1, false⟩,
   ⟨6455, 6463, 1024, 42, 14, 1, false⟩, ⟨6463, 6471, 1024, 42, 13, 1, false⟩]
private theorem b6r4cz_00_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 0 48 1 6471 1024 6439 1024 b6r4cz_00_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od0_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r4cz_00_od0_g0 :
    OnRect 10347 10354 27980 27982 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4cz_00_alpha 48 1 0
        6439 1024 6471 1024) :=
  b6r4cz_00_gOddSeg 0 6439 1024 (by decide) 6471 1024 (by decide)
    b6r4cz_00_od0_g0_boxes rfl b6r4cz_00_od0_g0_ok

private theorem b6r4cz_00_od2_g0_0 :
    b6r4cz_00_odBoxOk 2
      ⟨2097, 2101, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g0_1 :
    b6r4cz_00_odBoxOk 2
      ⟨2101, 2105, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g0_2 :
    b6r4cz_00_odBoxOk 2
      ⟨2105, 2109, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g0_3 :
    b6r4cz_00_odBoxOk 2
      ⟨2109, 2113, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g0_4 :
    b6r4cz_00_odBoxOk 2
      ⟨2113, 2117, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g0_5 :
    b6r4cz_00_odBoxOk 2
      ⟨2117, 2121, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g0_6 :
    b6r4cz_00_odBoxOk 2
      ⟨2121, 2125, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g0_7 :
    b6r4cz_00_odBoxOk 2
      ⟨2125, 2129, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r4cz_00_od2_g0_boxes : List OddFastBox :=
  [⟨2097, 2101, 512, 44, 15, 1, false⟩, ⟨2101, 2105, 512, 44, 15, 1, false⟩,
   ⟨2105, 2109, 512, 44, 15, 1, false⟩, ⟨2109, 2113, 512, 44, 15, 1, false⟩,
   ⟨2113, 2117, 512, 44, 15, 1, false⟩, ⟨2117, 2121, 512, 44, 15, 1, false⟩,
   ⟨2121, 2125, 512, 44, 15, 1, false⟩, ⟨2125, 2129, 512, 44, 14, 1, false⟩]
private theorem b6r4cz_00_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 2 48 1 2129 512 2097 512 b6r4cz_00_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6r4cz_00_od2_g0 :
    OnRect 10347 10354 27980 27982 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4cz_00_alpha 48 1 2
        2097 512 2129 512) :=
  b6r4cz_00_gOddSeg 2 2097 512 (by decide) 2129 512 (by decide)
    b6r4cz_00_od2_g0_boxes rfl b6r4cz_00_od2_g0_ok

private theorem b6r4cz_00_od2_g1_0 :
    b6r4cz_00_odBoxOk 2
      ⟨5909, 5919, 1024, 43, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g1_1 :
    b6r4cz_00_odBoxOk 2
      ⟨5919, 5924, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g1_2 :
    b6r4cz_00_odBoxOk 2
      ⟨5924, 5929, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g1_3 :
    b6r4cz_00_odBoxOk 2
      ⟨5929, 5934, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g1_4 :
    b6r4cz_00_odBoxOk 2
      ⟨5934, 5939, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g1_5 :
    b6r4cz_00_odBoxOk 2
      ⟨5939, 5944, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g1_6 :
    b6r4cz_00_odBoxOk 2
      ⟨5944, 5949, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g1_7 :
    b6r4cz_00_odBoxOk 2
      ⟨5949, 5954, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g1_8 :
    b6r4cz_00_odBoxOk 2
      ⟨5954, 5959, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g1_9 :
    b6r4cz_00_odBoxOk 2
      ⟨5959, 5964, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g1_10 :
    b6r4cz_00_odBoxOk 2
      ⟨5964, 5969, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g1_11 :
    b6r4cz_00_odBoxOk 2
      ⟨5969, 5974, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g1_12 :
    b6r4cz_00_odBoxOk 2
      ⟨5974, 5979, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g1_13 :
    b6r4cz_00_odBoxOk 2
      ⟨5979, 5984, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od2_g1_14 :
    b6r4cz_00_odBoxOk 2
      ⟨5984, 5989, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r4cz_00_od2_g1_boxes : List OddFastBox :=
  [⟨5909, 5919, 1024, 43, 16, 1, false⟩, ⟨5919, 5924, 1024, 49, 14, 1, false⟩,
   ⟨5924, 5929, 1024, 49, 14, 1, false⟩, ⟨5929, 5934, 1024, 49, 14, 1, false⟩,
   ⟨5934, 5939, 1024, 49, 14, 1, false⟩, ⟨5939, 5944, 1024, 49, 14, 1, false⟩,
   ⟨5944, 5949, 1024, 49, 14, 1, false⟩, ⟨5949, 5954, 1024, 49, 14, 1, false⟩,
   ⟨5954, 5959, 1024, 49, 14, 1, false⟩, ⟨5959, 5964, 1024, 49, 14, 1, false⟩,
   ⟨5964, 5969, 1024, 49, 14, 1, false⟩, ⟨5969, 5974, 1024, 49, 14, 1, false⟩,
   ⟨5974, 5979, 1024, 49, 14, 1, false⟩, ⟨5979, 5984, 1024, 49, 14, 1, false⟩,
   ⟨5984, 5989, 1024, 49, 14, 1, false⟩]
private theorem b6r4cz_00_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 2 48 1 5989 1024 5909 1024 b6r4cz_00_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od2_g1_14 <|
  checkOddSegFast_nil (by decide)

private theorem b6r4cz_00_od2_g1 :
    OnRect 10347 10354 27980 27982 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4cz_00_alpha 48 1 2
        5909 1024 5989 1024) :=
  b6r4cz_00_gOddSeg 2 5909 1024 (by decide) 5989 1024 (by decide)
    b6r4cz_00_od2_g1_boxes rfl b6r4cz_00_od2_g1_ok

private theorem b6r4cz_00_od3_g0_0 :
    b6r4cz_00_odBoxOk 3
      ⟨4740, 4743, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_g0_1 :
    b6r4cz_00_odBoxOk 3
      ⟨4743, 4746, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_g0_2 :
    b6r4cz_00_odBoxOk 3
      ⟨4746, 4749, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_g0_3 :
    b6r4cz_00_odBoxOk 3
      ⟨4749, 4752, 1024, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_g0_4 :
    b6r4cz_00_odBoxOk 3
      ⟨9504, 9507, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_g0_5 :
    b6r4cz_00_odBoxOk 3
      ⟨9507, 9510, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_g0_6 :
    b6r4cz_00_odBoxOk 3
      ⟨9510, 9513, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_g0_7 :
    b6r4cz_00_odBoxOk 3
      ⟨9513, 9516, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_g0_8 :
    b6r4cz_00_odBoxOk 3
      ⟨9516, 9519, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_g0_9 :
    b6r4cz_00_odBoxOk 3
      ⟨9519, 9522, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_g0_10 :
    b6r4cz_00_odBoxOk 3
      ⟨9522, 9525, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_g0_11 :
    b6r4cz_00_odBoxOk 3
      ⟨9525, 9528, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_g0_12 :
    b6r4cz_00_odBoxOk 3
      ⟨9528, 9531, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_g0_13 :
    b6r4cz_00_odBoxOk 3
      ⟨9531, 9537, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_g0_14 :
    b6r4cz_00_odBoxOk 3
      ⟨9537, 9543, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_g0_15 :
    b6r4cz_00_odBoxOk 3
      ⟨9543, 9549, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_g0_16 :
    b6r4cz_00_odBoxOk 3
      ⟨9549, 9555, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_g0_17 :
    b6r4cz_00_odBoxOk 3
      ⟨9555, 9561, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_g0_18 :
    b6r4cz_00_odBoxOk 3
      ⟨9561, 9573, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od3_g0_19 :
    b6r4cz_00_odBoxOk 3
      ⟨9573, 9576, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r4cz_00_od3_g0_boxes : List OddFastBox :=
  [⟨4740, 4743, 1024, 50, 16, 1, false⟩, ⟨4743, 4746, 1024, 50, 16, 1, false⟩,
   ⟨4746, 4749, 1024, 50, 17, 1, false⟩, ⟨4749, 4752, 1024, 50, 19, 1, false⟩,
   ⟨9504, 9507, 2048, 50, 17, 1, false⟩, ⟨9507, 9510, 2048, 50, 17, 1, false⟩,
   ⟨9510, 9513, 2048, 50, 18, 1, false⟩, ⟨9513, 9516, 2048, 50, 18, 1, false⟩,
   ⟨9516, 9519, 2048, 50, 18, 1, false⟩, ⟨9519, 9522, 2048, 50, 18, 1, false⟩,
   ⟨9522, 9525, 2048, 50, 18, 1, false⟩, ⟨9525, 9528, 2048, 50, 17, 1, false⟩,
   ⟨9528, 9531, 2048, 50, 17, 1, false⟩, ⟨9531, 9537, 2048, 50, 18, 1, false⟩,
   ⟨9537, 9543, 2048, 50, 17, 1, false⟩, ⟨9543, 9549, 2048, 50, 16, 1, false⟩,
   ⟨9549, 9555, 2048, 50, 16, 1, false⟩, ⟨9555, 9561, 2048, 50, 15, 1, false⟩,
   ⟨9561, 9573, 2048, 50, 18, 1, false⟩, ⟨9573, 9576, 2048, 50, 14, 1, false⟩]
private theorem b6r4cz_00_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 3 48 1 9576 2048 4740 1024 b6r4cz_00_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od3_g0_19 <|
  checkOddSegFast_nil (by decide)

private theorem b6r4cz_00_od3_g0 :
    OnRect 10347 10354 27980 27982 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4cz_00_alpha 48 1 3
        4740 1024 9576 2048) :=
  b6r4cz_00_gOddSeg 3 4740 1024 (by decide) 9576 2048 (by decide)
    b6r4cz_00_od3_g0_boxes rfl b6r4cz_00_od3_g0_ok

private theorem b6r4cz_00_od4_g0_0 :
    b6r4cz_00_odBoxOk 4
      ⟨1566, 1567, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od4_g0_1 :
    b6r4cz_00_odBoxOk 4
      ⟨1567, 1568, 256, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od4_g0_2 :
    b6r4cz_00_odBoxOk 4
      ⟨1568, 1569, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od4_g0_3 :
    b6r4cz_00_odBoxOk 4
      ⟨1569, 1570, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r4cz_00_od4_g0_boxes : List OddFastBox :=
  [⟨1566, 1567, 256, 48, 16, 1, false⟩, ⟨1567, 1568, 256, 48, 17, 1, false⟩,
   ⟨1568, 1569, 256, 48, 16, 1, false⟩, ⟨1569, 1570, 256, 48, 15, 1, false⟩]
private theorem b6r4cz_00_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 4 48 1 1570 256 1566 256 b6r4cz_00_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od4_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r4cz_00_od4_g0 :
    OnRect 10347 10354 27980 27982 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4cz_00_alpha 48 1 4
        1566 256 1570 256) :=
  b6r4cz_00_gOddSeg 4 1566 256 (by decide) 1570 256 (by decide)
    b6r4cz_00_od4_g0_boxes rfl b6r4cz_00_od4_g0_ok

private theorem b6r4cz_00_od5_g0_0 :
    b6r4cz_00_odBoxOk 5
      ⟨6747, 6752, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g0_1 :
    b6r4cz_00_odBoxOk 5
      ⟨6752, 6757, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g0_2 :
    b6r4cz_00_odBoxOk 5
      ⟨6757, 6762, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g0_3 :
    b6r4cz_00_odBoxOk 5
      ⟨6762, 6767, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g0_4 :
    b6r4cz_00_odBoxOk 5
      ⟨6767, 6772, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g0_5 :
    b6r4cz_00_odBoxOk 5
      ⟨6772, 6777, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g0_6 :
    b6r4cz_00_odBoxOk 5
      ⟨6777, 6782, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g0_7 :
    b6r4cz_00_odBoxOk 5
      ⟨6782, 6787, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g0_8 :
    b6r4cz_00_odBoxOk 5
      ⟨6787, 6792, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g0_9 :
    b6r4cz_00_odBoxOk 5
      ⟨6792, 6797, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g0_10 :
    b6r4cz_00_odBoxOk 5
      ⟨6797, 6802, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g0_11 :
    b6r4cz_00_odBoxOk 5
      ⟨6802, 6807, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g0_12 :
    b6r4cz_00_odBoxOk 5
      ⟨6807, 6812, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g0_13 :
    b6r4cz_00_odBoxOk 5
      ⟨6812, 6817, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g0_14 :
    b6r4cz_00_odBoxOk 5
      ⟨6817, 6822, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g0_15 :
    b6r4cz_00_odBoxOk 5
      ⟨6822, 6827, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r4cz_00_od5_g0_boxes : List OddFastBox :=
  [⟨6747, 6752, 1024, 48, 14, 1, false⟩, ⟨6752, 6757, 1024, 48, 14, 1, false⟩,
   ⟨6757, 6762, 1024, 48, 14, 1, false⟩, ⟨6762, 6767, 1024, 48, 14, 1, false⟩,
   ⟨6767, 6772, 1024, 48, 14, 1, false⟩, ⟨6772, 6777, 1024, 48, 14, 1, false⟩,
   ⟨6777, 6782, 1024, 48, 14, 1, false⟩, ⟨6782, 6787, 1024, 48, 14, 1, false⟩,
   ⟨6787, 6792, 1024, 48, 14, 1, false⟩, ⟨6792, 6797, 1024, 48, 14, 1, false⟩,
   ⟨6797, 6802, 1024, 48, 14, 1, false⟩, ⟨6802, 6807, 1024, 48, 14, 1, false⟩,
   ⟨6807, 6812, 1024, 48, 14, 1, false⟩, ⟨6812, 6817, 1024, 48, 14, 1, false⟩,
   ⟨6817, 6822, 1024, 48, 14, 1, false⟩, ⟨6822, 6827, 1024, 48, 14, 1, false⟩]
private theorem b6r4cz_00_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 5 48 1 6827 1024 6747 1024 b6r4cz_00_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6r4cz_00_od5_g0 :
    OnRect 10347 10354 27980 27982 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4cz_00_alpha 48 1 5
        6747 1024 6827 1024) :=
  b6r4cz_00_gOddSeg 5 6747 1024 (by decide) 6827 1024 (by decide)
    b6r4cz_00_od5_g0_boxes rfl b6r4cz_00_od5_g0_ok

private theorem b6r4cz_00_od5_g1_0 :
    b6r4cz_00_odBoxOk 5
      ⟨3586, 3589, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g1_1 :
    b6r4cz_00_odBoxOk 5
      ⟨3589, 3592, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g1_2 :
    b6r4cz_00_odBoxOk 5
      ⟨3592, 3595, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g1_3 :
    b6r4cz_00_odBoxOk 5
      ⟨3595, 3598, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g1_4 :
    b6r4cz_00_odBoxOk 5
      ⟨3598, 3601, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g1_5 :
    b6r4cz_00_odBoxOk 5
      ⟨3601, 3604, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g1_6 :
    b6r4cz_00_odBoxOk 5
      ⟨3604, 3607, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od5_g1_7 :
    b6r4cz_00_odBoxOk 5
      ⟨3607, 3610, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r4cz_00_od5_g1_boxes : List OddFastBox :=
  [⟨3586, 3589, 512, 47, 14, 1, false⟩, ⟨3589, 3592, 512, 47, 14, 1, false⟩,
   ⟨3592, 3595, 512, 47, 14, 1, false⟩, ⟨3595, 3598, 512, 47, 14, 1, false⟩,
   ⟨3598, 3601, 512, 47, 14, 1, false⟩, ⟨3601, 3604, 512, 47, 14, 1, false⟩,
   ⟨3604, 3607, 512, 47, 14, 1, false⟩, ⟨3607, 3610, 512, 47, 14, 1, false⟩]
private theorem b6r4cz_00_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 5 48 1 3610 512 3586 512 b6r4cz_00_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od5_g1_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6r4cz_00_od5_g1 :
    OnRect 10347 10354 27980 27982 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4cz_00_alpha 48 1 5
        3586 512 3610 512) :=
  b6r4cz_00_gOddSeg 5 3586 512 (by decide) 3610 512 (by decide)
    b6r4cz_00_od5_g1_boxes rfl b6r4cz_00_od5_g1_ok

private theorem b6r4cz_00_od6_g0_0 :
    b6r4cz_00_odBoxOk 6
      ⟨8141, 8143, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_g0_1 :
    b6r4cz_00_odBoxOk 6
      ⟨8143, 8145, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_g0_2 :
    b6r4cz_00_odBoxOk 6
      ⟨8145, 8147, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_g0_3 :
    b6r4cz_00_odBoxOk 6
      ⟨8147, 8151, 1024, 47, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_g0_4 :
    b6r4cz_00_odBoxOk 6
      ⟨8151, 8154, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_g0_5 :
    b6r4cz_00_odBoxOk 6
      ⟨8154, 8157, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r4cz_00_od6_g0_boxes : List OddFastBox :=
  [⟨8141, 8143, 1024, 47, 15, 1, false⟩, ⟨8143, 8145, 1024, 47, 15, 1, false⟩,
   ⟨8145, 8147, 1024, 47, 15, 1, false⟩, ⟨8147, 8151, 1024, 47, 17, 1, false⟩,
   ⟨8151, 8154, 1024, 47, 14, 1, false⟩, ⟨8154, 8157, 1024, 47, 13, 1, false⟩]
private theorem b6r4cz_00_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 6 48 1 8157 1024 8141 1024 b6r4cz_00_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od6_g0_5 <|
  checkOddSegFast_nil (by decide)

private theorem b6r4cz_00_od6_g0 :
    OnRect 10347 10354 27980 27982 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4cz_00_alpha 48 1 6
        8141 1024 8157 1024) :=
  b6r4cz_00_gOddSeg 6 8141 1024 (by decide) 8157 1024 (by decide)
    b6r4cz_00_od6_g0_boxes rfl b6r4cz_00_od6_g0_ok

private theorem b6r4cz_00_od8_g0_0 :
    b6r4cz_00_odBoxOk 8
      ⟨10377, 10385, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_g0_1 :
    b6r4cz_00_odBoxOk 8
      ⟨10385, 10393, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private def b6r4cz_00_od8_g0_boxes : List OddFastBox :=
  [⟨10377, 10385, 1024, 38, 12, 1, false⟩, ⟨10385, 10393, 1024, 38, 12, 1, false⟩]
private theorem b6r4cz_00_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 8 48 1 10393 1024 10377 1024 b6r4cz_00_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4cz_00_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r4cz_00_od8_g0 :
    OnRect 10347 10354 27980 27982 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4cz_00_alpha 48 1 8
        10377 1024 10393 1024) :=
  b6r4cz_00_gOddSeg 8 10377 1024 (by decide) 10393 1024 (by decide)
    b6r4cz_00_od8_g0_boxes rfl b6r4cz_00_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
