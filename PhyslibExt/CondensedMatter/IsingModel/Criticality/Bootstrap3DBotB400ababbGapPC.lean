/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbCore

/-!
# Tile-level gap boxes for `b4_00ababb` (windows the parent `pcp018` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b4_00ababb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b4_00ababb_m11 b4_00ababb_m12 b4_00ababb_m22
      b4_00ababb_m11Col b4_00ababb_m12Col b4_00ababb_m22Col
      b4_00ababb_hsI b4_00ababb_hσI b4_00ababb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20722 20736 52825 52850 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b4_00ababb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b4_00ababb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b4_00ababb_m11 b4_00ababb_m12 b4_00ababb_m22
    b4_00ababb_m11Col b4_00ababb_m12Col b4_00ababb_m22Col
    (by decide) (by decide) (by decide) b4_00ababb_mat_ok
    b4_00ababb_m11Col_ok b4_00ababb_m12Col_ok b4_00ababb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b4_00ababb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b4_00ababb_pPos b4_00ababb_pNeg
      b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20722 20736 52825 52850 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_00ababb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b4_00ababb_δ0I.Mem s35_scale
      (((52825 + 52850 - (20722 + 20736) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b4_00ababb_hδI.Mem s35_scale
      (((52850 - 52825 + (20736 - 20722) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b4_00ababb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b4_00ababb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b4_00ababb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b4_00ababb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b4_00ababb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b4_00ababb_psi_ok
    b4_00ababb_pPosCol_ok b4_00ababb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b4_00ababb_ev2_g0_0 :
    b4_00ababb_evBoxOk 2
      ⟨384, 385, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev2_g0_1 :
    b4_00ababb_evBoxOk 2
      ⟨385, 386, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private def b4_00ababb_ev2_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 8, 1⟩, ⟨385, 386, 128, 23, 6, 1⟩]
private theorem b4_00ababb_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b4_00ababb_m11 b4_00ababb_m12 b4_00ababb_m22
      b4_00ababb_m11Col b4_00ababb_m12Col b4_00ababb_m22Col
      b4_00ababb_hsI b4_00ababb_hσI b4_00ababb_heI
      2 48 1 386 128 384 128 b4_00ababb_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b4_00ababb_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b4_00ababb_ev2_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem b4_00ababb_ev2_g0 :
    OnRect 20722 20736 52825 52850 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b4_00ababb_alpha 48 1 2
        384 128 386 128) :=
  b4_00ababb_gEvenSeg 2 384 128 (by decide) 386 128 (by decide)
    b4_00ababb_ev2_g0_boxes rfl b4_00ababb_ev2_g0_ok

private theorem b4_00ababb_ev4_g0_0 :
    b4_00ababb_evBoxOk 4
      ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev4_g0_1 :
    b4_00ababb_evBoxOk 4
      ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev4_g0_2 :
    b4_00ababb_evBoxOk 4
      ⟨1283, 1284, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private def b4_00ababb_ev4_g0_boxes : List EvenFastBox :=
  [⟨1280, 1281, 256, 26, 7, 1⟩, ⟨1281, 1283, 256, 22, 6, 1⟩, ⟨1283, 1284, 256, 26, 5, 1⟩]
private theorem b4_00ababb_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b4_00ababb_m11 b4_00ababb_m12 b4_00ababb_m22
      b4_00ababb_m11Col b4_00ababb_m12Col b4_00ababb_m22Col
      b4_00ababb_hsI b4_00ababb_hσI b4_00ababb_heI
      4 48 1 1284 256 1280 256 b4_00ababb_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b4_00ababb_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b4_00ababb_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b4_00ababb_ev4_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b4_00ababb_ev4_g0 :
    OnRect 20722 20736 52825 52850 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b4_00ababb_alpha 48 1 4
        1280 256 1284 256) :=
  b4_00ababb_gEvenSeg 4 1280 256 (by decide) 1284 256 (by decide)
    b4_00ababb_ev4_g0_boxes rfl b4_00ababb_ev4_g0_ok

private theorem b4_00ababb_od0_g0_0 :
    b4_00ababb_odBoxOk 0
      ⟨96, 97, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private def b4_00ababb_od0_g0_boxes : List OddFastBox :=
  [⟨96, 97, 32, 45, 9, 1, false⟩]
private theorem b4_00ababb_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 0 48 1 97 32 96 32 b4_00ababb_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b4_00ababb_od0_g0 :
    OnRect 20722 20736 52825 52850 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_00ababb_alpha 48 1 0
        96 32 97 32) :=
  b4_00ababb_gOddSeg 0 96 32 (by decide) 97 32 (by decide)
    b4_00ababb_od0_g0_boxes rfl b4_00ababb_od0_g0_ok

private theorem b4_00ababb_od1_g0_0 :
    b4_00ababb_odBoxOk 1
      ⟨128, 129, 64, 46, 11, 1, true⟩ = true := by
  decide +kernel
private def b4_00ababb_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 11, 1, true⟩]
private theorem b4_00ababb_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 1 48 1 129 64 128 64 b4_00ababb_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b4_00ababb_od1_g0 :
    OnRect 20722 20736 52825 52850 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_00ababb_alpha 48 1 1
        128 64 129 64) :=
  b4_00ababb_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    b4_00ababb_od1_g0_boxes rfl b4_00ababb_od1_g0_ok

private theorem b4_00ababb_od2_g0_0 :
    b4_00ababb_odBoxOk 2
      ⟨839, 855, 256, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_1 :
    b4_00ababb_odBoxOk 2
      ⟨855, 871, 256, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_2 :
    b4_00ababb_odBoxOk 2
      ⟨871, 887, 256, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_3 :
    b4_00ababb_odBoxOk 2
      ⟨887, 903, 256, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_4 :
    b4_00ababb_odBoxOk 2
      ⟨903, 911, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_5 :
    b4_00ababb_odBoxOk 2
      ⟨911, 919, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_6 :
    b4_00ababb_odBoxOk 2
      ⟨919, 927, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_7 :
    b4_00ababb_odBoxOk 2
      ⟨927, 935, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_8 :
    b4_00ababb_odBoxOk 2
      ⟨935, 943, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_9 :
    b4_00ababb_odBoxOk 2
      ⟨943, 951, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_10 :
    b4_00ababb_odBoxOk 2
      ⟨951, 959, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_11 :
    b4_00ababb_odBoxOk 2
      ⟨959, 967, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_12 :
    b4_00ababb_odBoxOk 2
      ⟨967, 975, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_13 :
    b4_00ababb_odBoxOk 2
      ⟨975, 983, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_14 :
    b4_00ababb_odBoxOk 2
      ⟨983, 991, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_15 :
    b4_00ababb_odBoxOk 2
      ⟨991, 1007, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_16 :
    b4_00ababb_odBoxOk 2
      ⟨1007, 1023, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_17 :
    b4_00ababb_odBoxOk 2
      ⟨1023, 1039, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_18 :
    b4_00ababb_odBoxOk 2
      ⟨1039, 1055, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_19 :
    b4_00ababb_odBoxOk 2
      ⟨1055, 1071, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_20 :
    b4_00ababb_odBoxOk 2
      ⟨1071, 1087, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_21 :
    b4_00ababb_odBoxOk 2
      ⟨1087, 1103, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_22 :
    b4_00ababb_odBoxOk 2
      ⟨1103, 1119, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_23 :
    b4_00ababb_odBoxOk 2
      ⟨1119, 1127, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_24 :
    b4_00ababb_odBoxOk 2
      ⟨1127, 1135, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_25 :
    b4_00ababb_odBoxOk 2
      ⟨1135, 1143, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_26 :
    b4_00ababb_odBoxOk 2
      ⟨1143, 1151, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_27 :
    b4_00ababb_odBoxOk 2
      ⟨1151, 1159, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_28 :
    b4_00ababb_odBoxOk 2
      ⟨1159, 1167, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_29 :
    b4_00ababb_odBoxOk 2
      ⟨1167, 1175, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_30 :
    b4_00ababb_odBoxOk 2
      ⟨1175, 1183, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_31 :
    b4_00ababb_odBoxOk 2
      ⟨1183, 1191, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_32 :
    b4_00ababb_odBoxOk 2
      ⟨1191, 1199, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_33 :
    b4_00ababb_odBoxOk 2
      ⟨1199, 1207, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_34 :
    b4_00ababb_odBoxOk 2
      ⟨1207, 1215, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_35 :
    b4_00ababb_odBoxOk 2
      ⟨1215, 1223, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_36 :
    b4_00ababb_odBoxOk 2
      ⟨1223, 1231, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_37 :
    b4_00ababb_odBoxOk 2
      ⟨1231, 1239, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_38 :
    b4_00ababb_odBoxOk 2
      ⟨1239, 1247, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_39 :
    b4_00ababb_odBoxOk 2
      ⟨1247, 1255, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_40 :
    b4_00ababb_odBoxOk 2
      ⟨1255, 1263, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_41 :
    b4_00ababb_odBoxOk 2
      ⟨1263, 1271, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_42 :
    b4_00ababb_odBoxOk 2
      ⟨1271, 1279, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_43 :
    b4_00ababb_odBoxOk 2
      ⟨1279, 1295, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_44 :
    b4_00ababb_odBoxOk 2
      ⟨1295, 1311, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_45 :
    b4_00ababb_odBoxOk 2
      ⟨1311, 1323, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od2_g0_46 :
    b4_00ababb_odBoxOk 2
      ⟨1323, 1335, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def b4_00ababb_od2_g0_boxes : List OddFastBox :=
  [⟨839, 855, 256, 45, 11, 1, true⟩, ⟨855, 871, 256, 45, 12, 1, true⟩,
   ⟨871, 887, 256, 45, 12, 1, true⟩, ⟨887, 903, 256, 45, 12, 1, true⟩,
   ⟨903, 911, 256, 45, 11, 1, false⟩, ⟨911, 919, 256, 45, 11, 1, false⟩,
   ⟨919, 927, 256, 45, 11, 1, false⟩, ⟨927, 935, 256, 45, 11, 1, false⟩,
   ⟨935, 943, 256, 45, 11, 1, false⟩, ⟨943, 951, 256, 45, 11, 1, false⟩,
   ⟨951, 959, 256, 45, 11, 1, false⟩, ⟨959, 967, 256, 45, 10, 1, false⟩,
   ⟨967, 975, 256, 45, 10, 1, false⟩, ⟨975, 983, 256, 45, 10, 1, false⟩,
   ⟨983, 991, 256, 45, 10, 1, false⟩, ⟨991, 1007, 256, 45, 13, 1, false⟩,
   ⟨1007, 1023, 256, 45, 13, 1, false⟩, ⟨1023, 1039, 256, 45, 13, 1, false⟩,
   ⟨1039, 1055, 256, 44, 12, 1, false⟩, ⟨1055, 1071, 256, 44, 12, 1, false⟩,
   ⟨1071, 1087, 256, 44, 13, 1, false⟩, ⟨1087, 1103, 256, 44, 13, 1, false⟩,
   ⟨1103, 1119, 256, 44, 13, 1, false⟩, ⟨1119, 1127, 256, 44, 10, 1, false⟩,
   ⟨1127, 1135, 256, 44, 10, 1, false⟩, ⟨1135, 1143, 256, 44, 10, 1, false⟩,
   ⟨1143, 1151, 256, 44, 10, 1, false⟩, ⟨1151, 1159, 256, 44, 10, 1, false⟩,
   ⟨1159, 1167, 256, 44, 10, 1, false⟩, ⟨1167, 1175, 256, 44, 10, 1, false⟩,
   ⟨1175, 1183, 256, 44, 10, 1, false⟩, ⟨1183, 1191, 256, 44, 10, 1, false⟩,
   ⟨1191, 1199, 256, 44, 10, 1, false⟩, ⟨1199, 1207, 256, 44, 10, 1, false⟩,
   ⟨1207, 1215, 256, 44, 10, 1, false⟩, ⟨1215, 1223, 256, 44, 10, 1, false⟩,
   ⟨1223, 1231, 256, 44, 10, 1, false⟩, ⟨1231, 1239, 256, 44, 10, 1, false⟩,
   ⟨1239, 1247, 256, 44, 10, 1, false⟩, ⟨1247, 1255, 256, 44, 9, 1, false⟩,
   ⟨1255, 1263, 256, 44, 9, 1, false⟩, ⟨1263, 1271, 256, 44, 9, 1, false⟩,
   ⟨1271, 1279, 256, 44, 9, 1, false⟩, ⟨1279, 1295, 256, 44, 13, 1, false⟩,
   ⟨1295, 1311, 256, 43, 12, 1, false⟩, ⟨1311, 1323, 256, 43, 10, 1, false⟩,
   ⟨1323, 1335, 256, 43, 10, 1, false⟩]
private theorem b4_00ababb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 2 48 1 1335 256 839 256 b4_00ababb_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od2_g0_46 <|
  checkOddSegFast_nil (by decide)

private theorem b4_00ababb_od2_g0 :
    OnRect 20722 20736 52825 52850 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_00ababb_alpha 48 1 2
        839 256 1335 256) :=
  b4_00ababb_gOddSeg 2 839 256 (by decide) 1335 256 (by decide)
    b4_00ababb_od2_g0_boxes rfl b4_00ababb_od2_g0_ok

private theorem b4_00ababb_od3_g0_0 :
    b4_00ababb_odBoxOk 3
      ⟨128, 129, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_1 :
    b4_00ababb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_2 :
    b4_00ababb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_3 :
    b4_00ababb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_4 :
    b4_00ababb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_5 :
    b4_00ababb_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_6 :
    b4_00ababb_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_7 :
    b4_00ababb_odBoxOk 3
      ⟨135, 136, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_8 :
    b4_00ababb_odBoxOk 3
      ⟨272, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_9 :
    b4_00ababb_odBoxOk 3
      ⟨273, 274, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_10 :
    b4_00ababb_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_11 :
    b4_00ababb_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_12 :
    b4_00ababb_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_13 :
    b4_00ababb_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_14 :
    b4_00ababb_odBoxOk 3
      ⟨278, 279, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_15 :
    b4_00ababb_odBoxOk 3
      ⟨558, 559, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_16 :
    b4_00ababb_odBoxOk 3
      ⟨559, 560, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_17 :
    b4_00ababb_odBoxOk 3
      ⟨560, 561, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_18 :
    b4_00ababb_odBoxOk 3
      ⟨561, 562, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_19 :
    b4_00ababb_odBoxOk 3
      ⟨562, 563, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_20 :
    b4_00ababb_odBoxOk 3
      ⟨563, 564, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_21 :
    b4_00ababb_odBoxOk 3
      ⟨564, 565, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_22 :
    b4_00ababb_odBoxOk 3
      ⟨565, 566, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_23 :
    b4_00ababb_odBoxOk 3
      ⟨566, 567, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_24 :
    b4_00ababb_odBoxOk 3
      ⟨567, 568, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_25 :
    b4_00ababb_odBoxOk 3
      ⟨568, 569, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_26 :
    b4_00ababb_odBoxOk 3
      ⟨569, 570, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_27 :
    b4_00ababb_odBoxOk 3
      ⟨570, 571, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_28 :
    b4_00ababb_odBoxOk 3
      ⟨571, 572, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_29 :
    b4_00ababb_odBoxOk 3
      ⟨572, 573, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_30 :
    b4_00ababb_odBoxOk 3
      ⟨573, 574, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_31 :
    b4_00ababb_odBoxOk 3
      ⟨574, 575, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_32 :
    b4_00ababb_odBoxOk 3
      ⟨575, 577, 128, 44, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_33 :
    b4_00ababb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_34 :
    b4_00ababb_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_35 :
    b4_00ababb_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_36 :
    b4_00ababb_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_37 :
    b4_00ababb_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_38 :
    b4_00ababb_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_39 :
    b4_00ababb_odBoxOk 3
      ⟨583, 585, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_40 :
    b4_00ababb_odBoxOk 3
      ⟨585, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_41 :
    b4_00ababb_odBoxOk 3
      ⟨587, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_42 :
    b4_00ababb_odBoxOk 3
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_43 :
    b4_00ababb_odBoxOk 3
      ⟨591, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_44 :
    b4_00ababb_odBoxOk 3
      ⟨593, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_45 :
    b4_00ababb_odBoxOk 3
      ⟨595, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_46 :
    b4_00ababb_odBoxOk 3
      ⟨597, 599, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_47 :
    b4_00ababb_odBoxOk 3
      ⟨599, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_48 :
    b4_00ababb_odBoxOk 3
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_49 :
    b4_00ababb_odBoxOk 3
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_50 :
    b4_00ababb_odBoxOk 3
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_51 :
    b4_00ababb_odBoxOk 3
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_52 :
    b4_00ababb_odBoxOk 3
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_53 :
    b4_00ababb_odBoxOk 3
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_54 :
    b4_00ababb_odBoxOk 3
      ⟨613, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_55 :
    b4_00ababb_odBoxOk 3
      ⟨615, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_56 :
    b4_00ababb_odBoxOk 3
      ⟨617, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_57 :
    b4_00ababb_odBoxOk 3
      ⟨619, 623, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_58 :
    b4_00ababb_odBoxOk 3
      ⟨623, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_59 :
    b4_00ababb_odBoxOk 3
      ⟨627, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_60 :
    b4_00ababb_odBoxOk 3
      ⟨631, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_61 :
    b4_00ababb_odBoxOk 3
      ⟨635, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_62 :
    b4_00ababb_odBoxOk 3
      ⟨639, 643, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_63 :
    b4_00ababb_odBoxOk 3
      ⟨643, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_64 :
    b4_00ababb_odBoxOk 3
      ⟨647, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_65 :
    b4_00ababb_odBoxOk 3
      ⟨651, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_66 :
    b4_00ababb_odBoxOk 3
      ⟨655, 659, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_67 :
    b4_00ababb_odBoxOk 3
      ⟨659, 663, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_68 :
    b4_00ababb_odBoxOk 3
      ⟨663, 667, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_69 :
    b4_00ababb_odBoxOk 3
      ⟨667, 671, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_70 :
    b4_00ababb_odBoxOk 3
      ⟨671, 675, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_71 :
    b4_00ababb_odBoxOk 3
      ⟨675, 679, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_72 :
    b4_00ababb_odBoxOk 3
      ⟨679, 683, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_73 :
    b4_00ababb_odBoxOk 3
      ⟨683, 687, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_74 :
    b4_00ababb_odBoxOk 3
      ⟨687, 691, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_75 :
    b4_00ababb_odBoxOk 3
      ⟨691, 695, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_76 :
    b4_00ababb_odBoxOk 3
      ⟨695, 703, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_77 :
    b4_00ababb_odBoxOk 3
      ⟨703, 711, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_78 :
    b4_00ababb_odBoxOk 3
      ⟨1422, 1433, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_g0_79 :
    b4_00ababb_odBoxOk 3
      ⟨1433, 1444, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def b4_00ababb_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 11, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 15, 1, true⟩,
   ⟨272, 273, 64, 44, 12, 1, true⟩, ⟨273, 274, 64, 44, 13, 1, true⟩,
   ⟨274, 275, 64, 44, 13, 1, true⟩, ⟨275, 276, 64, 44, 13, 1, true⟩,
   ⟨276, 277, 64, 44, 14, 1, true⟩, ⟨277, 278, 64, 44, 14, 1, true⟩,
   ⟨278, 279, 64, 44, 15, 1, true⟩, ⟨558, 559, 128, 44, 14, 1, true⟩,
   ⟨559, 560, 128, 44, 14, 1, true⟩, ⟨560, 561, 128, 44, 14, 1, true⟩,
   ⟨561, 562, 128, 44, 14, 1, true⟩, ⟨562, 563, 128, 44, 15, 1, true⟩,
   ⟨563, 564, 128, 44, 15, 1, true⟩, ⟨564, 565, 128, 44, 15, 1, true⟩,
   ⟨565, 566, 128, 44, 15, 1, true⟩, ⟨566, 567, 128, 44, 15, 1, true⟩,
   ⟨567, 568, 128, 44, 15, 1, true⟩, ⟨568, 569, 128, 44, 15, 1, true⟩,
   ⟨569, 570, 128, 44, 15, 1, true⟩, ⟨570, 571, 128, 44, 15, 1, true⟩,
   ⟨571, 572, 128, 44, 14, 1, true⟩, ⟨572, 573, 128, 44, 14, 1, true⟩,
   ⟨573, 574, 128, 44, 14, 1, true⟩, ⟨574, 575, 128, 44, 14, 1, true⟩,
   ⟨575, 577, 128, 44, 17, 4, true⟩, ⟨577, 578, 128, 44, 14, 1, false⟩,
   ⟨578, 579, 128, 44, 14, 1, false⟩, ⟨579, 580, 128, 44, 13, 1, false⟩,
   ⟨580, 581, 128, 44, 13, 1, false⟩, ⟨581, 582, 128, 44, 13, 1, false⟩,
   ⟨582, 583, 128, 44, 13, 1, false⟩, ⟨583, 585, 128, 44, 16, 1, false⟩,
   ⟨585, 587, 128, 44, 14, 1, false⟩, ⟨587, 589, 128, 44, 14, 1, false⟩,
   ⟨589, 591, 128, 44, 13, 1, false⟩, ⟨591, 593, 128, 44, 13, 1, false⟩,
   ⟨593, 595, 128, 44, 13, 1, false⟩, ⟨595, 597, 128, 44, 13, 1, false⟩,
   ⟨597, 599, 128, 44, 12, 1, false⟩, ⟨599, 601, 128, 44, 12, 1, false⟩,
   ⟨601, 603, 128, 44, 12, 1, false⟩, ⟨603, 605, 128, 44, 12, 1, false⟩,
   ⟨605, 607, 128, 44, 12, 1, false⟩, ⟨607, 609, 128, 44, 12, 1, false⟩,
   ⟨609, 611, 128, 44, 12, 1, false⟩, ⟨611, 613, 128, 44, 12, 1, false⟩,
   ⟨613, 615, 128, 44, 12, 1, false⟩, ⟨615, 617, 128, 44, 12, 1, false⟩,
   ⟨617, 619, 128, 44, 12, 1, false⟩, ⟨619, 623, 128, 44, 14, 1, false⟩,
   ⟨623, 627, 128, 44, 13, 1, false⟩, ⟨627, 631, 128, 44, 13, 1, false⟩,
   ⟨631, 635, 128, 44, 13, 1, false⟩, ⟨635, 639, 128, 44, 12, 1, false⟩,
   ⟨639, 643, 128, 44, 12, 1, false⟩, ⟨643, 647, 128, 43, 12, 1, false⟩,
   ⟨647, 651, 128, 43, 12, 1, false⟩, ⟨651, 655, 128, 43, 12, 1, false⟩,
   ⟨655, 659, 128, 43, 11, 1, false⟩, ⟨659, 663, 128, 43, 11, 1, false⟩,
   ⟨663, 667, 128, 43, 11, 1, false⟩, ⟨667, 671, 128, 43, 11, 1, false⟩,
   ⟨671, 675, 128, 43, 11, 1, false⟩, ⟨675, 679, 128, 43, 10, 1, false⟩,
   ⟨679, 683, 128, 43, 10, 1, false⟩, ⟨683, 687, 128, 43, 10, 1, false⟩,
   ⟨687, 691, 128, 43, 10, 1, false⟩, ⟨691, 695, 128, 43, 10, 1, false⟩,
   ⟨695, 703, 128, 43, 12, 1, false⟩, ⟨703, 711, 128, 43, 11, 1, false⟩,
   ⟨1422, 1433, 256, 43, 10, 1, false⟩, ⟨1433, 1444, 256, 43, 10, 1, false⟩]
private theorem b4_00ababb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 3 48 1 1444 256 128 32 b4_00ababb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od3_g0_79 <|
  checkOddSegFast_nil (by decide)

private theorem b4_00ababb_od3_g0 :
    OnRect 20722 20736 52825 52850 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_00ababb_alpha 48 1 3
        128 32 1444 256) :=
  b4_00ababb_gOddSeg 3 128 32 (by decide) 1444 256 (by decide)
    b4_00ababb_od3_g0_boxes rfl b4_00ababb_od3_g0_ok

private theorem b4_00ababb_od4_g0_0 :
    b4_00ababb_odBoxOk 4
      ⟨3003, 3019, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_1 :
    b4_00ababb_odBoxOk 4
      ⟨3019, 3035, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_2 :
    b4_00ababb_odBoxOk 4
      ⟨3035, 3051, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_3 :
    b4_00ababb_odBoxOk 4
      ⟨3051, 3067, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_4 :
    b4_00ababb_odBoxOk 4
      ⟨3067, 3075, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_5 :
    b4_00ababb_odBoxOk 4
      ⟨3075, 3083, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_6 :
    b4_00ababb_odBoxOk 4
      ⟨3083, 3091, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_7 :
    b4_00ababb_odBoxOk 4
      ⟨3091, 3099, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_8 :
    b4_00ababb_odBoxOk 4
      ⟨3099, 3107, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_9 :
    b4_00ababb_odBoxOk 4
      ⟨3107, 3115, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_10 :
    b4_00ababb_odBoxOk 4
      ⟨3115, 3123, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_11 :
    b4_00ababb_odBoxOk 4
      ⟨3123, 3131, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_12 :
    b4_00ababb_odBoxOk 4
      ⟨3131, 3139, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_13 :
    b4_00ababb_odBoxOk 4
      ⟨3139, 3147, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_14 :
    b4_00ababb_odBoxOk 4
      ⟨3147, 3155, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_15 :
    b4_00ababb_odBoxOk 4
      ⟨3155, 3163, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_16 :
    b4_00ababb_odBoxOk 4
      ⟨3163, 3171, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_17 :
    b4_00ababb_odBoxOk 4
      ⟨3171, 3179, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_18 :
    b4_00ababb_odBoxOk 4
      ⟨3179, 3187, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_19 :
    b4_00ababb_odBoxOk 4
      ⟨3187, 3203, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_20 :
    b4_00ababb_odBoxOk 4
      ⟨3203, 3219, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_21 :
    b4_00ababb_odBoxOk 4
      ⟨3219, 3235, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_22 :
    b4_00ababb_odBoxOk 4
      ⟨3235, 3247, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od4_g0_23 :
    b4_00ababb_odBoxOk 4
      ⟨3247, 3259, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private def b4_00ababb_od4_g0_boxes : List OddFastBox :=
  [⟨3003, 3019, 512, 43, 10, 1, false⟩, ⟨3019, 3035, 512, 43, 10, 1, false⟩,
   ⟨3035, 3051, 512, 43, 11, 1, false⟩, ⟨3051, 3067, 512, 43, 11, 1, false⟩,
   ⟨3067, 3075, 512, 43, 10, 1, false⟩, ⟨3075, 3083, 512, 42, 10, 1, false⟩,
   ⟨3083, 3091, 512, 42, 11, 1, false⟩, ⟨3091, 3099, 512, 42, 11, 1, false⟩,
   ⟨3099, 3107, 512, 42, 11, 1, false⟩, ⟨3107, 3115, 512, 42, 11, 1, false⟩,
   ⟨3115, 3123, 512, 42, 11, 1, false⟩, ⟨3123, 3131, 512, 42, 11, 1, false⟩,
   ⟨3131, 3139, 512, 42, 11, 1, false⟩, ⟨3139, 3147, 512, 42, 11, 1, false⟩,
   ⟨3147, 3155, 512, 42, 11, 1, false⟩, ⟨3155, 3163, 512, 42, 11, 1, false⟩,
   ⟨3163, 3171, 512, 42, 11, 1, false⟩, ⟨3171, 3179, 512, 42, 11, 1, false⟩,
   ⟨3179, 3187, 512, 42, 10, 1, false⟩, ⟨3187, 3203, 512, 42, 13, 1, false⟩,
   ⟨3203, 3219, 512, 42, 11, 1, false⟩, ⟨3219, 3235, 512, 42, 10, 1, false⟩,
   ⟨3235, 3247, 512, 42, 9, 1, false⟩, ⟨3247, 3259, 512, 42, 9, 1, false⟩]
private theorem b4_00ababb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 4 48 1 3259 512 3003 512 b4_00ababb_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od4_g0_23 <|
  checkOddSegFast_nil (by decide)

private theorem b4_00ababb_od4_g0 :
    OnRect 20722 20736 52825 52850 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_00ababb_alpha 48 1 4
        3003 512 3259 512) :=
  b4_00ababb_gOddSeg 4 3003 512 (by decide) 3259 512 (by decide)
    b4_00ababb_od4_g0_boxes rfl b4_00ababb_od4_g0_ok

private theorem b4_00ababb_od5_g0_0 :
    b4_00ababb_odBoxOk 5
      ⟨3195, 3211, 512, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_1 :
    b4_00ababb_odBoxOk 5
      ⟨3211, 3227, 512, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_2 :
    b4_00ababb_odBoxOk 5
      ⟨3227, 3243, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_3 :
    b4_00ababb_odBoxOk 5
      ⟨3243, 3259, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_4 :
    b4_00ababb_odBoxOk 5
      ⟨3259, 3267, 512, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_5 :
    b4_00ababb_odBoxOk 5
      ⟨3267, 3275, 512, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_6 :
    b4_00ababb_odBoxOk 5
      ⟨3275, 3283, 512, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_7 :
    b4_00ababb_odBoxOk 5
      ⟨3283, 3291, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_8 :
    b4_00ababb_odBoxOk 5
      ⟨3291, 3299, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_9 :
    b4_00ababb_odBoxOk 5
      ⟨3299, 3307, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_10 :
    b4_00ababb_odBoxOk 5
      ⟨3307, 3315, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_11 :
    b4_00ababb_odBoxOk 5
      ⟨3315, 3323, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_12 :
    b4_00ababb_odBoxOk 5
      ⟨3323, 3331, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_13 :
    b4_00ababb_odBoxOk 5
      ⟨3331, 3339, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_14 :
    b4_00ababb_odBoxOk 5
      ⟨3339, 3347, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_15 :
    b4_00ababb_odBoxOk 5
      ⟨3347, 3355, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_16 :
    b4_00ababb_odBoxOk 5
      ⟨3355, 3363, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_17 :
    b4_00ababb_odBoxOk 5
      ⟨3363, 3371, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_18 :
    b4_00ababb_odBoxOk 5
      ⟨3371, 3379, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_19 :
    b4_00ababb_odBoxOk 5
      ⟨3379, 3387, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_20 :
    b4_00ababb_odBoxOk 5
      ⟨3387, 3395, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_21 :
    b4_00ababb_odBoxOk 5
      ⟨3395, 3403, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_22 :
    b4_00ababb_odBoxOk 5
      ⟨3403, 3411, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_23 :
    b4_00ababb_odBoxOk 5
      ⟨3411, 3419, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_24 :
    b4_00ababb_odBoxOk 5
      ⟨3419, 3427, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_25 :
    b4_00ababb_odBoxOk 5
      ⟨3427, 3435, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_26 :
    b4_00ababb_odBoxOk 5
      ⟨3435, 3443, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_27 :
    b4_00ababb_odBoxOk 5
      ⟨3443, 3451, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_28 :
    b4_00ababb_odBoxOk 5
      ⟨3451, 3459, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_29 :
    b4_00ababb_odBoxOk 5
      ⟨3459, 3467, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_30 :
    b4_00ababb_odBoxOk 5
      ⟨3467, 3475, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_31 :
    b4_00ababb_odBoxOk 5
      ⟨3475, 3483, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_32 :
    b4_00ababb_odBoxOk 5
      ⟨3483, 3491, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_33 :
    b4_00ababb_odBoxOk 5
      ⟨3491, 3499, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_34 :
    b4_00ababb_odBoxOk 5
      ⟨3499, 3507, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_35 :
    b4_00ababb_odBoxOk 5
      ⟨3507, 3515, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_36 :
    b4_00ababb_odBoxOk 5
      ⟨3515, 3523, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_37 :
    b4_00ababb_odBoxOk 5
      ⟨3523, 3531, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_38 :
    b4_00ababb_odBoxOk 5
      ⟨3531, 3539, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_39 :
    b4_00ababb_odBoxOk 5
      ⟨3539, 3547, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_40 :
    b4_00ababb_odBoxOk 5
      ⟨3547, 3555, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_41 :
    b4_00ababb_odBoxOk 5
      ⟨3555, 3563, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_42 :
    b4_00ababb_odBoxOk 5
      ⟨3563, 3571, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_43 :
    b4_00ababb_odBoxOk 5
      ⟨3571, 3579, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_44 :
    b4_00ababb_odBoxOk 5
      ⟨3579, 3595, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_45 :
    b4_00ababb_odBoxOk 5
      ⟨3595, 3611, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_46 :
    b4_00ababb_odBoxOk 5
      ⟨3611, 3627, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_47 :
    b4_00ababb_odBoxOk 5
      ⟨3627, 3643, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_48 :
    b4_00ababb_odBoxOk 5
      ⟨3643, 3659, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_49 :
    b4_00ababb_odBoxOk 5
      ⟨3659, 3675, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_50 :
    b4_00ababb_odBoxOk 5
      ⟨3675, 3691, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_51 :
    b4_00ababb_odBoxOk 5
      ⟨3691, 3707, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_52 :
    b4_00ababb_odBoxOk 5
      ⟨3707, 3723, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_53 :
    b4_00ababb_odBoxOk 5
      ⟨3723, 3739, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_54 :
    b4_00ababb_odBoxOk 5
      ⟨3739, 3755, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_55 :
    b4_00ababb_odBoxOk 5
      ⟨3755, 3771, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_56 :
    b4_00ababb_odBoxOk 5
      ⟨3771, 3787, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_57 :
    b4_00ababb_odBoxOk 5
      ⟨3787, 3803, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_58 :
    b4_00ababb_odBoxOk 5
      ⟨3803, 3819, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_59 :
    b4_00ababb_odBoxOk 5
      ⟨3819, 3835, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_60 :
    b4_00ababb_odBoxOk 5
      ⟨3835, 3851, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od5_g0_61 :
    b4_00ababb_odBoxOk 5
      ⟨3851, 3867, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def b4_00ababb_od5_g0_boxes : List OddFastBox :=
  [⟨3195, 3211, 512, 42, 10, 1, true⟩, ⟨3211, 3227, 512, 42, 11, 1, true⟩,
   ⟨3227, 3243, 512, 42, 12, 1, true⟩, ⟨3243, 3259, 512, 42, 13, 1, true⟩,
   ⟨3259, 3267, 512, 42, 11, 1, true⟩, ⟨3267, 3275, 512, 42, 11, 1, true⟩,
   ⟨3275, 3283, 512, 42, 11, 1, true⟩, ⟨3283, 3291, 512, 42, 12, 1, true⟩,
   ⟨3291, 3299, 512, 42, 12, 1, true⟩, ⟨3299, 3307, 512, 42, 12, 1, true⟩,
   ⟨3307, 3315, 512, 42, 12, 1, true⟩, ⟨3315, 3323, 512, 42, 12, 1, true⟩,
   ⟨3323, 3331, 512, 42, 12, 1, true⟩, ⟨3331, 3339, 512, 42, 13, 1, false⟩,
   ⟨3339, 3347, 512, 42, 13, 1, false⟩, ⟨3347, 3355, 512, 42, 13, 1, false⟩,
   ⟨3355, 3363, 512, 42, 12, 1, false⟩, ⟨3363, 3371, 512, 42, 12, 1, false⟩,
   ⟨3371, 3379, 512, 42, 12, 1, false⟩, ⟨3379, 3387, 512, 42, 12, 1, false⟩,
   ⟨3387, 3395, 512, 42, 12, 1, false⟩, ⟨3395, 3403, 512, 42, 12, 1, false⟩,
   ⟨3403, 3411, 512, 42, 11, 1, false⟩, ⟨3411, 3419, 512, 42, 11, 1, false⟩,
   ⟨3419, 3427, 512, 42, 11, 1, false⟩, ⟨3427, 3435, 512, 42, 11, 1, false⟩,
   ⟨3435, 3443, 512, 42, 11, 1, false⟩, ⟨3443, 3451, 512, 42, 11, 1, false⟩,
   ⟨3451, 3459, 512, 42, 11, 1, false⟩, ⟨3459, 3467, 512, 42, 11, 1, false⟩,
   ⟨3467, 3475, 512, 42, 11, 1, false⟩, ⟨3475, 3483, 512, 42, 11, 1, false⟩,
   ⟨3483, 3491, 512, 42, 11, 1, false⟩, ⟨3491, 3499, 512, 42, 11, 1, false⟩,
   ⟨3499, 3507, 512, 42, 11, 1, false⟩, ⟨3507, 3515, 512, 42, 11, 1, false⟩,
   ⟨3515, 3523, 512, 42, 11, 1, false⟩, ⟨3523, 3531, 512, 42, 11, 1, false⟩,
   ⟨3531, 3539, 512, 42, 11, 1, false⟩, ⟨3539, 3547, 512, 42, 11, 1, false⟩,
   ⟨3547, 3555, 512, 42, 11, 1, false⟩, ⟨3555, 3563, 512, 42, 11, 1, false⟩,
   ⟨3563, 3571, 512, 42, 11, 1, false⟩, ⟨3571, 3579, 512, 42, 11, 1, false⟩,
   ⟨3579, 3595, 512, 42, 15, 1, false⟩, ⟨3595, 3611, 512, 41, 14, 1, false⟩,
   ⟨3611, 3627, 512, 41, 13, 1, false⟩, ⟨3627, 3643, 512, 41, 13, 1, false⟩,
   ⟨3643, 3659, 512, 41, 13, 1, false⟩, ⟨3659, 3675, 512, 41, 12, 1, false⟩,
   ⟨3675, 3691, 512, 41, 12, 1, false⟩, ⟨3691, 3707, 512, 41, 12, 1, false⟩,
   ⟨3707, 3723, 512, 41, 11, 1, false⟩, ⟨3723, 3739, 512, 41, 11, 1, false⟩,
   ⟨3739, 3755, 512, 41, 11, 1, false⟩, ⟨3755, 3771, 512, 41, 11, 1, false⟩,
   ⟨3771, 3787, 512, 41, 10, 1, false⟩, ⟨3787, 3803, 512, 41, 10, 1, false⟩,
   ⟨3803, 3819, 512, 41, 10, 1, false⟩, ⟨3819, 3835, 512, 41, 10, 1, false⟩,
   ⟨3835, 3851, 512, 41, 10, 1, false⟩, ⟨3851, 3867, 512, 41, 10, 1, false⟩]
private theorem b4_00ababb_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 5 48 1 3867 512 3195 512 b4_00ababb_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od5_g0_61 <|
  checkOddSegFast_nil (by decide)

private theorem b4_00ababb_od5_g0 :
    OnRect 20722 20736 52825 52850 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_00ababb_alpha 48 1 5
        3195 512 3867 512) :=
  b4_00ababb_gOddSeg 5 3195 512 (by decide) 3867 512 (by decide)
    b4_00ababb_od5_g0_boxes rfl b4_00ababb_od5_g0_ok

private theorem b4_00ababb_od7_g0_0 :
    b4_00ababb_odBoxOk 7
      ⟨8605, 8637, 1024, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_g0_1 :
    b4_00ababb_odBoxOk 7
      ⟨8637, 8653, 1024, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_g0_2 :
    b4_00ababb_odBoxOk 7
      ⟨8653, 8669, 1024, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_g0_3 :
    b4_00ababb_odBoxOk 7
      ⟨8669, 8685, 1024, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_g0_4 :
    b4_00ababb_odBoxOk 7
      ⟨8685, 8701, 1024, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_g0_5 :
    b4_00ababb_odBoxOk 7
      ⟨8701, 8717, 1024, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_g0_6 :
    b4_00ababb_odBoxOk 7
      ⟨8717, 8733, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_g0_7 :
    b4_00ababb_odBoxOk 7
      ⟨8733, 8749, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_g0_8 :
    b4_00ababb_odBoxOk 7
      ⟨8749, 8765, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_g0_9 :
    b4_00ababb_odBoxOk 7
      ⟨8765, 8781, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_g0_10 :
    b4_00ababb_odBoxOk 7
      ⟨8781, 8797, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_g0_11 :
    b4_00ababb_odBoxOk 7
      ⟨8797, 8813, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_g0_12 :
    b4_00ababb_odBoxOk 7
      ⟨8813, 8845, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od7_g0_13 :
    b4_00ababb_odBoxOk 7
      ⟨8845, 8861, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private def b4_00ababb_od7_g0_boxes : List OddFastBox :=
  [⟨8605, 8637, 1024, 40, 12, 1, true⟩, ⟨8637, 8653, 1024, 40, 10, 1, true⟩,
   ⟨8653, 8669, 1024, 40, 11, 1, true⟩, ⟨8669, 8685, 1024, 40, 11, 1, true⟩,
   ⟨8685, 8701, 1024, 40, 12, 1, true⟩, ⟨8701, 8717, 1024, 40, 12, 1, true⟩,
   ⟨8717, 8733, 1024, 40, 12, 1, false⟩, ⟨8733, 8749, 1024, 40, 12, 1, false⟩,
   ⟨8749, 8765, 1024, 40, 12, 1, false⟩, ⟨8765, 8781, 1024, 40, 11, 1, false⟩,
   ⟨8781, 8797, 1024, 40, 11, 1, false⟩, ⟨8797, 8813, 1024, 40, 10, 1, false⟩,
   ⟨8813, 8845, 1024, 40, 13, 1, false⟩, ⟨8845, 8861, 1024, 40, 10, 1, false⟩]
private theorem b4_00ababb_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 7 48 1 8861 1024 8605 1024 b4_00ababb_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od7_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od7_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od7_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od7_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od7_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od7_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od7_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od7_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od7_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od7_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b4_00ababb_od7_g0_13 <|
  checkOddSegFast_nil (by decide)

private theorem b4_00ababb_od7_g0 :
    OnRect 20722 20736 52825 52850 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_00ababb_alpha 48 1 7
        8605 1024 8861 1024) :=
  b4_00ababb_gOddSeg 7 8605 1024 (by decide) 8861 1024 (by decide)
    b4_00ababb_od7_g0_boxes rfl b4_00ababb_od7_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
