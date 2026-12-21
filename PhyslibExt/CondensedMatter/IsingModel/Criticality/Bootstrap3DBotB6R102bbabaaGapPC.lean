/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaCore

/-!
# Tile-level gap boxes for `b6r1_02bbabaa` (windows the parent `pcp011` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r1_02bbabaa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r1_02bbabaa_m11 b6r1_02bbabaa_m12
        b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 82930 82937 223440 223460 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r1_02bbabaa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r1_02bbabaa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
    b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
    (by decide) (by decide) (by decide) b6r1_02bbabaa_mat_ok
    b6r1_02bbabaa_m11Col_ok b6r1_02bbabaa_m12Col_ok b6r1_02bbabaa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r1_02bbabaa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg
      b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 82930 82937 223440 223460 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_02bbabaa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r1_02bbabaa_δ0I.Mem s35_scale
      (((223440 + 223460 - (82930 + 82937) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r1_02bbabaa_hδI.Mem s35_scale
      (((223460 - 223440 + (82937 - 82930) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r1_02bbabaa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r1_02bbabaa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r1_02bbabaa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r1_02bbabaa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide)
      b6r1_02bbabaa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r1_02bbabaa_psi_ok
    b6r1_02bbabaa_pPosCol_ok b6r1_02bbabaa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r1_02bbabaa_ev2_g0_0 :
    b6r1_02bbabaa_evBoxOk 2
      ⟨768, 769, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev2_g0_1 :
    b6r1_02bbabaa_evBoxOk 2
      ⟨769, 771, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev2_g0_2 :
    b6r1_02bbabaa_evBoxOk 2
      ⟨771, 772, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private def b6r1_02bbabaa_ev2_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 8, 1⟩, ⟨769, 771, 256, 23, 7, 1⟩, ⟨771, 772, 256, 27, 6, 1⟩]
private theorem b6r1_02bbabaa_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      2 48 1 772 256 768 256 b6r1_02bbabaa_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r1_02bbabaa_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r1_02bbabaa_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r1_02bbabaa_ev2_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r1_02bbabaa_ev2_g0 :
    OnRect 82930 82937 223440 223460 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r1_02bbabaa_alpha 48 1 2
        768 256 772 256) :=
  b6r1_02bbabaa_gEvenSeg 2 768 256 (by decide) 772 256 (by decide)
    b6r1_02bbabaa_ev2_g0_boxes rfl b6r1_02bbabaa_ev2_g0_ok

private theorem b6r1_02bbabaa_ev4_g0_0 :
    b6r1_02bbabaa_evBoxOk 4
      ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev4_g0_1 :
    b6r1_02bbabaa_evBoxOk 4
      ⟨1281, 1283, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev4_g0_2 :
    b6r1_02bbabaa_evBoxOk 4
      ⟨1283, 1284, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private def b6r1_02bbabaa_ev4_g0_boxes : List EvenFastBox :=
  [⟨1280, 1281, 256, 26, 7, 1⟩, ⟨1281, 1283, 256, 22, 7, 1⟩, ⟨1283, 1284, 256, 26, 7, 1⟩]
private theorem b6r1_02bbabaa_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      4 48 1 1284 256 1280 256 b6r1_02bbabaa_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r1_02bbabaa_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r1_02bbabaa_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r1_02bbabaa_ev4_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r1_02bbabaa_ev4_g0 :
    OnRect 82930 82937 223440 223460 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r1_02bbabaa_alpha 48 1 4
        1280 256 1284 256) :=
  b6r1_02bbabaa_gEvenSeg 4 1280 256 (by decide) 1284 256 (by decide)
    b6r1_02bbabaa_ev4_g0_boxes rfl b6r1_02bbabaa_ev4_g0_ok

private theorem b6r1_02bbabaa_od0_g0_0 :
    b6r1_02bbabaa_odBoxOk 0
      ⟨384, 385, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od0_g0_1 :
    b6r1_02bbabaa_odBoxOk 0
      ⟨385, 386, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def b6r1_02bbabaa_od0_g0_boxes : List OddFastBox :=
  [⟨384, 385, 128, 45, 16, 1, false⟩, ⟨385, 386, 128, 45, 11, 1, false⟩]
private theorem b6r1_02bbabaa_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 0 48 1 386 128 384 128 b6r1_02bbabaa_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_02bbabaa_od0_g0 :
    OnRect 82930 82937 223440 223460 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_02bbabaa_alpha 48 1 0
        384 128 386 128) :=
  b6r1_02bbabaa_gOddSeg 0 384 128 (by decide) 386 128 (by decide)
    b6r1_02bbabaa_od0_g0_boxes rfl b6r1_02bbabaa_od0_g0_ok

private theorem b6r1_02bbabaa_od0_g1_0 :
    b6r1_02bbabaa_odBoxOk 0
      ⟨6599, 6607, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od0_g1_1 :
    b6r1_02bbabaa_odBoxOk 0
      ⟨6607, 6615, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_02bbabaa_od0_g1_boxes : List OddFastBox :=
  [⟨6599, 6607, 1024, 42, 13, 1, false⟩, ⟨6607, 6615, 1024, 42, 13, 1, false⟩]
private theorem b6r1_02bbabaa_od0_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 0 48 1 6615 1024 6599 1024 b6r1_02bbabaa_od0_g1_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od0_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od0_g1_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_02bbabaa_od0_g1 :
    OnRect 82930 82937 223440 223460 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_02bbabaa_alpha 48 1 0
        6599 1024 6615 1024) :=
  b6r1_02bbabaa_gOddSeg 0 6599 1024 (by decide) 6615 1024 (by decide)
    b6r1_02bbabaa_od0_g1_boxes rfl b6r1_02bbabaa_od0_g1_ok

private theorem b6r1_02bbabaa_od1_g0_0 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨512, 513, 256, 52, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_g0_1 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨513, 515, 256, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_g0_2 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨515, 516, 256, 52, 8, 1, true⟩ = true := by
  decide +kernel
private def b6r1_02bbabaa_od1_g0_boxes : List OddFastBox :=
  [⟨512, 513, 256, 52, 17, 1, true⟩, ⟨513, 515, 256, 46, 11, 1, true⟩,
   ⟨515, 516, 256, 52, 8, 1, true⟩]
private theorem b6r1_02bbabaa_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 1 48 1 516 256 512 256 b6r1_02bbabaa_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_02bbabaa_od1_g0 :
    OnRect 82930 82937 223440 223460 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_02bbabaa_alpha 48 1 1
        512 256 516 256) :=
  b6r1_02bbabaa_gOddSeg 1 512 256 (by decide) 516 256 (by decide)
    b6r1_02bbabaa_od1_g0_boxes rfl b6r1_02bbabaa_od1_g0_ok

private theorem b6r1_02bbabaa_od2_g0_0 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨4150, 4159, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_1 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨4159, 4168, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_2 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨4168, 4177, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_3 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨8354, 8363, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_4 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨8363, 8372, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_5 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨8372, 8381, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_6 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨8381, 8390, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_7 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨8390, 8399, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_8 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨8399, 8408, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_9 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨8408, 8417, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_10 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨8417, 8426, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_11 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨8426, 8435, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_12 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨8435, 8444, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_13 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨8444, 8453, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_14 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨8453, 8462, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_15 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨8462, 8471, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_16 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨8471, 8480, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_17 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨8480, 8489, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_18 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨8489, 8498, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_19 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨4249, 4258, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_20 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨4258, 4267, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_21 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨4267, 4276, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_22 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨4276, 4285, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g0_23 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨4285, 4294, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r1_02bbabaa_od2_g0_boxes : List OddFastBox :=
  [⟨4150, 4159, 1024, 44, 15, 1, false⟩, ⟨4159, 4168, 1024, 44, 15, 1, false⟩,
   ⟨4168, 4177, 1024, 44, 15, 1, false⟩, ⟨8354, 8363, 2048, 50, 15, 1, false⟩,
   ⟨8363, 8372, 2048, 50, 15, 1, false⟩, ⟨8372, 8381, 2048, 50, 15, 1, false⟩,
   ⟨8381, 8390, 2048, 50, 15, 1, false⟩, ⟨8390, 8399, 2048, 50, 15, 1, false⟩,
   ⟨8399, 8408, 2048, 50, 15, 1, false⟩, ⟨8408, 8417, 2048, 50, 15, 1, false⟩,
   ⟨8417, 8426, 2048, 50, 16, 1, false⟩, ⟨8426, 8435, 2048, 50, 16, 1, false⟩,
   ⟨8435, 8444, 2048, 50, 15, 1, false⟩, ⟨8444, 8453, 2048, 50, 15, 1, false⟩,
   ⟨8453, 8462, 2048, 50, 15, 1, false⟩, ⟨8462, 8471, 2048, 50, 15, 1, false⟩,
   ⟨8471, 8480, 2048, 50, 15, 1, false⟩, ⟨8480, 8489, 2048, 50, 15, 1, false⟩,
   ⟨8489, 8498, 2048, 50, 15, 1, false⟩, ⟨4249, 4258, 1024, 44, 16, 1, false⟩,
   ⟨4258, 4267, 1024, 44, 15, 1, false⟩, ⟨4267, 4276, 1024, 44, 15, 1, false⟩,
   ⟨4276, 4285, 1024, 44, 14, 1, false⟩, ⟨4285, 4294, 1024, 44, 14, 1, false⟩]
private theorem b6r1_02bbabaa_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 2 48 1 4294 1024 4150 1024 b6r1_02bbabaa_od2_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g0_23 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_02bbabaa_od2_g0 :
    OnRect 82930 82937 223440 223460 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_02bbabaa_alpha 48 1 2
        4150 1024 4294 1024) :=
  b6r1_02bbabaa_gOddSeg 2 4150 1024 (by decide) 4294 1024 (by decide)
    b6r1_02bbabaa_od2_g0_boxes rfl b6r1_02bbabaa_od2_g0_ok

private theorem b6r1_02bbabaa_od2_g1_0 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨5848, 5859, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g1_1 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨5859, 5870, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g1_2 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨5870, 5881, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g1_3 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨5881, 5892, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g1_4 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨5892, 5903, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g1_5 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨5903, 5914, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g1_6 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨5914, 5925, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g1_7 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨5925, 5936, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g1_8 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨5936, 5947, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g1_9 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨5947, 5958, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g1_10 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨5958, 5969, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g1_11 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨5969, 5980, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g1_12 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨5980, 5991, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g1_13 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨5991, 6002, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g1_14 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨6002, 6013, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od2_g1_15 :
    b6r1_02bbabaa_odBoxOk 2
      ⟨6013, 6024, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_02bbabaa_od2_g1_boxes : List OddFastBox :=
  [⟨5848, 5859, 1024, 43, 14, 1, false⟩, ⟨5859, 5870, 1024, 43, 14, 1, false⟩,
   ⟨5870, 5881, 1024, 43, 15, 1, false⟩, ⟨5881, 5892, 1024, 43, 15, 1, false⟩,
   ⟨5892, 5903, 1024, 43, 15, 1, false⟩, ⟨5903, 5914, 1024, 43, 15, 1, false⟩,
   ⟨5914, 5925, 1024, 43, 15, 1, false⟩, ⟨5925, 5936, 1024, 43, 15, 1, false⟩,
   ⟨5936, 5947, 1024, 43, 15, 1, false⟩, ⟨5947, 5958, 1024, 43, 15, 1, false⟩,
   ⟨5958, 5969, 1024, 43, 15, 1, false⟩, ⟨5969, 5980, 1024, 43, 15, 1, false⟩,
   ⟨5980, 5991, 1024, 43, 14, 1, false⟩, ⟨5991, 6002, 1024, 43, 14, 1, false⟩,
   ⟨6002, 6013, 1024, 43, 14, 1, false⟩, ⟨6013, 6024, 1024, 43, 13, 1, false⟩]
private theorem b6r1_02bbabaa_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 2 48 1 6024 1024 5848 1024 b6r1_02bbabaa_od2_g1_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od2_g1_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_02bbabaa_od2_g1 :
    OnRect 82930 82937 223440 223460 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_02bbabaa_alpha 48 1 2
        5848 1024 6024 1024) :=
  b6r1_02bbabaa_gOddSeg 2 5848 1024 (by decide) 6024 1024 (by decide)
    b6r1_02bbabaa_od2_g1_boxes rfl b6r1_02bbabaa_od2_g1_ok

private theorem b6r1_02bbabaa_od3_g0_0 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨9380, 9389, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_1 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨9389, 9398, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_2 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨9398, 9407, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_3 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨9407, 9416, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_4 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨9416, 9425, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_5 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨9425, 9434, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_6 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨9434, 9443, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_7 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨9443, 9452, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_8 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨9452, 9461, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_9 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨9461, 9470, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_10 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨18940, 18949, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_11 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨18949, 18958, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_12 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨18958, 18967, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_13 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨18967, 18976, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_14 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨18976, 18985, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_15 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨18985, 18994, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_16 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨18994, 19003, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_17 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19003, 19012, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_18 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19012, 19021, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_19 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19021, 19030, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_20 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19030, 19039, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_21 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19039, 19048, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_22 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19048, 19057, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_23 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19057, 19066, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_24 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19066, 19075, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_25 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19075, 19084, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_26 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19084, 19093, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_27 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19093, 19111, 4096, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_28 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19111, 19129, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_29 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19129, 19147, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_30 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19147, 19165, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_31 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19165, 19183, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_32 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19183, 19201, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_33 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19201, 19219, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_34 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19219, 19237, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_35 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19237, 19255, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_36 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨19255, 19291, 4096, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_37 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨38582, 38627, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od3_g0_38 :
    b6r1_02bbabaa_odBoxOk 3
      ⟨38627, 38672, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r1_02bbabaa_od3_g0_boxes : List OddFastBox :=
  [⟨9380, 9389, 2048, 50, 14, 1, false⟩, ⟨9389, 9398, 2048, 50, 14, 1, false⟩,
   ⟨9398, 9407, 2048, 50, 14, 1, false⟩, ⟨9407, 9416, 2048, 50, 14, 1, false⟩,
   ⟨9416, 9425, 2048, 50, 14, 1, false⟩, ⟨9425, 9434, 2048, 50, 15, 1, false⟩,
   ⟨9434, 9443, 2048, 50, 15, 1, false⟩, ⟨9443, 9452, 2048, 50, 16, 1, false⟩,
   ⟨9452, 9461, 2048, 50, 16, 1, false⟩, ⟨9461, 9470, 2048, 50, 17, 1, false⟩,
   ⟨18940, 18949, 4096, 50, 15, 1, false⟩, ⟨18949, 18958, 4096, 50, 16, 1, false⟩,
   ⟨18958, 18967, 4096, 50, 16, 1, false⟩, ⟨18967, 18976, 4096, 50, 16, 1, false⟩,
   ⟨18976, 18985, 4096, 50, 16, 1, false⟩, ⟨18985, 18994, 4096, 50, 16, 1, false⟩,
   ⟨18994, 19003, 4096, 50, 16, 1, false⟩, ⟨19003, 19012, 4096, 50, 16, 1, false⟩,
   ⟨19012, 19021, 4096, 50, 17, 1, false⟩, ⟨19021, 19030, 4096, 50, 17, 1, false⟩,
   ⟨19030, 19039, 4096, 50, 16, 1, false⟩, ⟨19039, 19048, 4096, 50, 16, 1, false⟩,
   ⟨19048, 19057, 4096, 50, 16, 1, false⟩, ⟨19057, 19066, 4096, 50, 16, 1, false⟩,
   ⟨19066, 19075, 4096, 50, 16, 1, false⟩, ⟨19075, 19084, 4096, 50, 16, 1, false⟩,
   ⟨19084, 19093, 4096, 50, 16, 1, false⟩, ⟨19093, 19111, 4096, 50, 18, 1, false⟩,
   ⟨19111, 19129, 4096, 50, 16, 1, false⟩, ⟨19129, 19147, 4096, 50, 16, 1, false⟩,
   ⟨19147, 19165, 4096, 50, 16, 1, false⟩, ⟨19165, 19183, 4096, 50, 15, 1, false⟩,
   ⟨19183, 19201, 4096, 50, 15, 1, false⟩, ⟨19201, 19219, 4096, 50, 14, 1, false⟩,
   ⟨19219, 19237, 4096, 50, 14, 1, false⟩, ⟨19237, 19255, 4096, 50, 14, 1, false⟩,
   ⟨19255, 19291, 4096, 44, 16, 1, false⟩, ⟨38582, 38627, 8192, 50, 14, 1, false⟩,
   ⟨38627, 38672, 8192, 50, 14, 1, false⟩]
private theorem b6r1_02bbabaa_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 3 48 1 38672 8192 9380 2048 b6r1_02bbabaa_od3_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od3_g0_38 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_02bbabaa_od3_g0 :
    OnRect 82930 82937 223440 223460 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_02bbabaa_alpha 48 1 3
        9380 2048 38672 8192) :=
  b6r1_02bbabaa_gOddSeg 3 9380 2048 (by decide) 38672 8192 (by decide)
    b6r1_02bbabaa_od3_g0_boxes rfl b6r1_02bbabaa_od3_g0_ok

private theorem b6r1_02bbabaa_od4_g0_0 :
    b6r1_02bbabaa_odBoxOk 4
      ⟨3129, 3132, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od4_g0_1 :
    b6r1_02bbabaa_odBoxOk 4
      ⟨3132, 3135, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od4_g0_2 :
    b6r1_02bbabaa_odBoxOk 4
      ⟨3135, 3138, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od4_g0_3 :
    b6r1_02bbabaa_odBoxOk 4
      ⟨3138, 3141, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od4_g0_4 :
    b6r1_02bbabaa_odBoxOk 4
      ⟨3141, 3144, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od4_g0_5 :
    b6r1_02bbabaa_odBoxOk 4
      ⟨1572, 1575, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od4_g0_6 :
    b6r1_02bbabaa_odBoxOk 4
      ⟨3150, 3153, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_02bbabaa_od4_g0_boxes : List OddFastBox :=
  [⟨3129, 3132, 512, 48, 13, 1, false⟩, ⟨3132, 3135, 512, 48, 13, 1, false⟩,
   ⟨3135, 3138, 512, 48, 13, 1, false⟩, ⟨3138, 3141, 512, 48, 13, 1, false⟩,
   ⟨3141, 3144, 512, 48, 13, 1, false⟩, ⟨1572, 1575, 256, 42, 15, 1, false⟩,
   ⟨3150, 3153, 512, 48, 13, 1, false⟩]
private theorem b6r1_02bbabaa_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 4 48 1 3153 512 3129 512 b6r1_02bbabaa_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od4_g0_6 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_02bbabaa_od4_g0 :
    OnRect 82930 82937 223440 223460 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_02bbabaa_alpha 48 1 4
        3129 512 3153 512) :=
  b6r1_02bbabaa_gOddSeg 4 3129 512 (by decide) 3153 512 (by decide)
    b6r1_02bbabaa_od4_g0_boxes rfl b6r1_02bbabaa_od4_g0_ok

private theorem b6r1_02bbabaa_od5_g0_0 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13448, 13457, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_1 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13457, 13466, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_2 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13466, 13475, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_3 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13475, 13484, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_4 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13484, 13493, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_5 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13493, 13502, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_6 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13502, 13511, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_7 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13511, 13520, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_8 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13520, 13529, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_9 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13529, 13538, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_10 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13538, 13547, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_11 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13547, 13556, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_12 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13556, 13565, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_13 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13565, 13574, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_14 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13574, 13583, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_15 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13583, 13592, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_16 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13592, 13601, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_17 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13601, 13610, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_18 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13610, 13619, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_19 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13619, 13628, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_20 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13628, 13637, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_21 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13637, 13646, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_22 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13646, 13655, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_23 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13655, 13664, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_24 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13664, 13673, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_25 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13673, 13682, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_26 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13682, 13691, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_27 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13691, 13700, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_28 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13700, 13709, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_29 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13709, 13727, 2048, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g0_30 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨13727, 13736, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_02bbabaa_od5_g0_boxes : List OddFastBox :=
  [⟨13448, 13457, 2048, 48, 14, 1, false⟩, ⟨13457, 13466, 2048, 48, 14, 1, false⟩,
   ⟨13466, 13475, 2048, 48, 14, 1, false⟩, ⟨13475, 13484, 2048, 48, 14, 1, false⟩,
   ⟨13484, 13493, 2048, 48, 14, 1, false⟩, ⟨13493, 13502, 2048, 48, 15, 1, false⟩,
   ⟨13502, 13511, 2048, 48, 15, 1, false⟩, ⟨13511, 13520, 2048, 48, 15, 1, false⟩,
   ⟨13520, 13529, 2048, 48, 16, 1, false⟩, ⟨13529, 13538, 2048, 48, 16, 1, false⟩,
   ⟨13538, 13547, 2048, 48, 16, 1, false⟩, ⟨13547, 13556, 2048, 48, 16, 1, false⟩,
   ⟨13556, 13565, 2048, 48, 16, 1, false⟩, ⟨13565, 13574, 2048, 48, 16, 1, false⟩,
   ⟨13574, 13583, 2048, 48, 16, 1, false⟩, ⟨13583, 13592, 2048, 48, 16, 1, false⟩,
   ⟨13592, 13601, 2048, 48, 16, 1, false⟩, ⟨13601, 13610, 2048, 48, 15, 1, false⟩,
   ⟨13610, 13619, 2048, 48, 15, 1, false⟩, ⟨13619, 13628, 2048, 48, 15, 1, false⟩,
   ⟨13628, 13637, 2048, 48, 14, 1, false⟩, ⟨13637, 13646, 2048, 48, 14, 1, false⟩,
   ⟨13646, 13655, 2048, 48, 14, 1, false⟩, ⟨13655, 13664, 2048, 48, 14, 1, false⟩,
   ⟨13664, 13673, 2048, 48, 14, 1, false⟩, ⟨13673, 13682, 2048, 48, 14, 1, false⟩,
   ⟨13682, 13691, 2048, 48, 14, 1, false⟩, ⟨13691, 13700, 2048, 48, 14, 1, false⟩,
   ⟨13700, 13709, 2048, 48, 14, 1, false⟩, ⟨13709, 13727, 2048, 42, 16, 1, false⟩,
   ⟨13727, 13736, 2048, 48, 13, 1, false⟩]
private theorem b6r1_02bbabaa_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 5 48 1 13736 2048 13448 2048 b6r1_02bbabaa_od5_g0_boxes =
          true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g0_30 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_02bbabaa_od5_g0 :
    OnRect 82930 82937 223440 223460 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_02bbabaa_alpha 48 1 5
        13448 2048 13736 2048) :=
  b6r1_02bbabaa_gOddSeg 5 13448 2048 (by decide) 13736 2048 (by decide)
    b6r1_02bbabaa_od5_g0_boxes rfl b6r1_02bbabaa_od5_g0_ok

private theorem b6r1_02bbabaa_od5_g1_0 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14438, 14447, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_1 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14447, 14456, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_2 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14456, 14465, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_3 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14465, 14474, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_4 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14474, 14483, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_5 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14483, 14492, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_6 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14492, 14501, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_7 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14501, 14510, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_8 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14510, 14519, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_9 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14519, 14528, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_10 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14528, 14537, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_11 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14537, 14546, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_12 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14546, 14555, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_13 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14555, 14564, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_14 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14564, 14573, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_15 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14573, 14582, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_16 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14582, 14591, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_17 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14591, 14600, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_18 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14600, 14609, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_19 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14609, 14618, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_20 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14618, 14627, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_21 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14627, 14636, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_22 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14636, 14645, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_23 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14645, 14654, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_24 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14654, 14663, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_25 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14663, 14672, 2048, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_26 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14672, 14681, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_27 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨14681, 14690, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_28 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨7345, 7354, 1024, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_g1_29 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨7354, 7363, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r1_02bbabaa_od5_g1_boxes : List OddFastBox :=
  [⟨14438, 14447, 2048, 47, 13, 1, false⟩, ⟨14447, 14456, 2048, 47, 13, 1, false⟩,
   ⟨14456, 14465, 2048, 47, 13, 1, false⟩, ⟨14465, 14474, 2048, 47, 14, 1, false⟩,
   ⟨14474, 14483, 2048, 47, 14, 1, false⟩, ⟨14483, 14492, 2048, 47, 14, 1, false⟩,
   ⟨14492, 14501, 2048, 47, 14, 1, false⟩, ⟨14501, 14510, 2048, 47, 14, 1, false⟩,
   ⟨14510, 14519, 2048, 47, 14, 1, false⟩, ⟨14519, 14528, 2048, 47, 14, 1, false⟩,
   ⟨14528, 14537, 2048, 47, 14, 1, false⟩, ⟨14537, 14546, 2048, 47, 14, 1, false⟩,
   ⟨14546, 14555, 2048, 47, 14, 1, false⟩, ⟨14555, 14564, 2048, 47, 14, 1, false⟩,
   ⟨14564, 14573, 2048, 47, 14, 1, false⟩, ⟨14573, 14582, 2048, 47, 14, 1, false⟩,
   ⟨14582, 14591, 2048, 47, 14, 1, false⟩, ⟨14591, 14600, 2048, 47, 14, 1, false⟩,
   ⟨14600, 14609, 2048, 47, 14, 1, false⟩, ⟨14609, 14618, 2048, 47, 14, 1, false⟩,
   ⟨14618, 14627, 2048, 47, 14, 1, false⟩, ⟨14627, 14636, 2048, 47, 14, 1, false⟩,
   ⟨14636, 14645, 2048, 47, 14, 1, false⟩, ⟨14645, 14654, 2048, 47, 14, 1, false⟩,
   ⟨14654, 14663, 2048, 47, 14, 1, false⟩, ⟨14663, 14672, 2048, 47, 14, 1, false⟩,
   ⟨14672, 14681, 2048, 47, 13, 1, false⟩, ⟨14681, 14690, 2048, 47, 13, 1, false⟩,
   ⟨7345, 7354, 1024, 41, 16, 1, false⟩, ⟨7354, 7363, 1024, 41, 14, 1, false⟩]
private theorem b6r1_02bbabaa_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 5 48 1 7363 1024 14438 2048 b6r1_02bbabaa_od5_g1_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_g1_29 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_02bbabaa_od5_g1 :
    OnRect 82930 82937 223440 223460 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_02bbabaa_alpha 48 1 5
        14438 2048 7363 1024) :=
  b6r1_02bbabaa_gOddSeg 5 14438 2048 (by decide) 7363 1024 (by decide)
    b6r1_02bbabaa_od5_g1_boxes rfl b6r1_02bbabaa_od5_g1_ok

private theorem b6r1_02bbabaa_od6_g0_0 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨8109, 8117, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_g0_1 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨8117, 8125, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_g0_2 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨8125, 8133, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_g0_3 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨8133, 8141, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_02bbabaa_od6_g0_boxes : List OddFastBox :=
  [⟨8109, 8117, 1024, 41, 13, 1, false⟩, ⟨8117, 8125, 1024, 41, 13, 1, false⟩,
   ⟨8125, 8133, 1024, 41, 13, 1, false⟩, ⟨8133, 8141, 1024, 41, 13, 1, false⟩]
private theorem b6r1_02bbabaa_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 6 48 1 8141 1024 8109 1024 b6r1_02bbabaa_od6_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_02bbabaa_od6_g0 :
    OnRect 82930 82937 223440 223460 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_02bbabaa_alpha 48 1 6
        8109 1024 8141 1024) :=
  b6r1_02bbabaa_gOddSeg 6 8109 1024 (by decide) 8141 1024 (by decide)
    b6r1_02bbabaa_od6_g0_boxes rfl b6r1_02bbabaa_od6_g0_ok

private theorem b6r1_02bbabaa_od7_g0_0 :
    b6r1_02bbabaa_odBoxOk 7
      ⟨4547, 4549, 512, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od7_g0_1 :
    b6r1_02bbabaa_odBoxOk 7
      ⟨4549, 4551, 512, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od7_g0_2 :
    b6r1_02bbabaa_odBoxOk 7
      ⟨4551, 4553, 512, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od7_g0_3 :
    b6r1_02bbabaa_odBoxOk 7
      ⟨4553, 4555, 512, 46, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_02bbabaa_od7_g0_boxes : List OddFastBox :=
  [⟨4547, 4549, 512, 46, 13, 1, false⟩, ⟨4549, 4551, 512, 46, 13, 1, false⟩,
   ⟨4551, 4553, 512, 46, 13, 1, false⟩, ⟨4553, 4555, 512, 46, 13, 1, false⟩]
private theorem b6r1_02bbabaa_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 7 48 1 4555 512 4547 512 b6r1_02bbabaa_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od7_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_02bbabaa_od7_g0 :
    OnRect 82930 82937 223440 223460 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_02bbabaa_alpha 48 1 7
        4547 512 4555 512) :=
  b6r1_02bbabaa_gOddSeg 7 4547 512 (by decide) 4555 512 (by decide)
    b6r1_02bbabaa_od7_g0_boxes rfl b6r1_02bbabaa_od7_g0_ok

private theorem b6r1_02bbabaa_od8_g0_0 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨10387, 10391, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_g0_1 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨10391, 10395, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_g0_2 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨10395, 10399, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_g0_3 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨10399, 10403, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_g0_4 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨10403, 10411, 1024, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_g0_5 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨10411, 10419, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_02bbabaa_od8_g0_boxes : List OddFastBox :=
  [⟨10387, 10391, 1024, 44, 12, 1, false⟩, ⟨10391, 10395, 1024, 44, 13, 1, false⟩,
   ⟨10395, 10399, 1024, 44, 13, 1, false⟩, ⟨10399, 10403, 1024, 44, 12, 1, false⟩,
   ⟨10403, 10411, 1024, 38, 14, 1, false⟩, ⟨10411, 10419, 1024, 38, 13, 1, false⟩]
private theorem b6r1_02bbabaa_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 8 48 1 10419 1024 10387 1024 b6r1_02bbabaa_od8_g0_boxes =
          true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_g0_5 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_02bbabaa_od8_g0 :
    OnRect 82930 82937 223440 223460 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_02bbabaa_alpha 48 1 8
        10387 1024 10419 1024) :=
  b6r1_02bbabaa_gOddSeg 8 10387 1024 (by decide) 10419 1024 (by decide)
    b6r1_02bbabaa_od8_g0_boxes rfl b6r1_02bbabaa_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
