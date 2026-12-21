/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B02bbCore

/-!
# Tile-level gap boxes for `b6r2b_02bb` (windows the parent `pcp012` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r2b_02bb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r2b_02bb_m11 b6r2b_02bb_m12 b6r2b_02bb_m22
      b6r2b_02bb_m11Col b6r2b_02bb_m12Col b6r2b_02bb_m22Col
      b6r2b_02bb_hsI b6r2b_02bb_hσI b6r2b_02bb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20729 20736 55910 55920 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r2b_02bb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r2b_02bb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r2b_02bb_m11 b6r2b_02bb_m12 b6r2b_02bb_m22
    b6r2b_02bb_m11Col b6r2b_02bb_m12Col b6r2b_02bb_m22Col
    (by decide) (by decide) (by decide) b6r2b_02bb_mat_ok
    b6r2b_02bb_m11Col_ok b6r2b_02bb_m12Col_ok b6r2b_02bb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r2b_02bb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r2b_02bb_pPos b6r2b_02bb_pNeg
      b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20729 20736 55910 55920 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2b_02bb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r2b_02bb_δ0I.Mem s35_scale
      (((55910 + 55920 - (20729 + 20736) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r2b_02bb_hδI.Mem s35_scale
      (((55920 - 55910 + (20736 - 20729) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r2b_02bb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r2b_02bb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r2b_02bb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r2b_02bb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r2b_02bb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r2b_02bb_psi_ok
    b6r2b_02bb_pPosCol_ok b6r2b_02bb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r2b_02bb_od0_g0_0 :
    b6r2b_02bb_odBoxOk 0
      ⟨768, 769, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od0_g0_1 :
    b6r2b_02bb_odBoxOk 0
      ⟨769, 771, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od0_g0_2 :
    b6r2b_02bb_odBoxOk 0
      ⟨771, 772, 256, 51, 9, 1, false⟩ = true := by
  decide +kernel
private def b6r2b_02bb_od0_g0_boxes : List OddFastBox :=
  [⟨768, 769, 256, 51, 15, 1, false⟩, ⟨769, 771, 256, 45, 11, 1, false⟩,
   ⟨771, 772, 256, 51, 9, 1, false⟩]
private theorem b6r2b_02bb_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 0 48 1 772 256 768 256 b6r2b_02bb_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od0_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2b_02bb_od0_g0 :
    OnRect 20729 20736 55910 55920 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2b_02bb_alpha 48 1 0
        768 256 772 256) :=
  b6r2b_02bb_gOddSeg 0 768 256 (by decide) 772 256 (by decide)
    b6r2b_02bb_od0_g0_boxes rfl b6r2b_02bb_od0_g0_ok

private theorem b6r2b_02bb_od1_g0_0 :
    b6r2b_02bb_odBoxOk 1
      ⟨512, 513, 256, 52, 18, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od1_g0_1 :
    b6r2b_02bb_odBoxOk 1
      ⟨513, 515, 256, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od1_g0_2 :
    b6r2b_02bb_odBoxOk 1
      ⟨515, 516, 256, 52, 8, 1, true⟩ = true := by
  decide +kernel
private def b6r2b_02bb_od1_g0_boxes : List OddFastBox :=
  [⟨512, 513, 256, 52, 18, 1, true⟩, ⟨513, 515, 256, 46, 11, 1, true⟩,
   ⟨515, 516, 256, 52, 8, 1, true⟩]
private theorem b6r2b_02bb_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 1 48 1 516 256 512 256 b6r2b_02bb_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od1_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2b_02bb_od1_g0 :
    OnRect 20729 20736 55910 55920 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2b_02bb_alpha 48 1 1
        512 256 516 256) :=
  b6r2b_02bb_gOddSeg 1 512 256 (by decide) 516 256 (by decide)
    b6r2b_02bb_od1_g0_boxes rfl b6r2b_02bb_od1_g0_ok

private theorem b6r2b_02bb_od2_g0_0 :
    b6r2b_02bb_odBoxOk 2
      ⟨4089, 4098, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_1 :
    b6r2b_02bb_odBoxOk 2
      ⟨4098, 4107, 1024, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_2 :
    b6r2b_02bb_odBoxOk 2
      ⟨8214, 8223, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_3 :
    b6r2b_02bb_odBoxOk 2
      ⟨8223, 8232, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_4 :
    b6r2b_02bb_odBoxOk 2
      ⟨8232, 8241, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_5 :
    b6r2b_02bb_odBoxOk 2
      ⟨8241, 8250, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_6 :
    b6r2b_02bb_odBoxOk 2
      ⟨8250, 8259, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_7 :
    b6r2b_02bb_odBoxOk 2
      ⟨8259, 8268, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_8 :
    b6r2b_02bb_odBoxOk 2
      ⟨8268, 8277, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_9 :
    b6r2b_02bb_odBoxOk 2
      ⟨8277, 8286, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_10 :
    b6r2b_02bb_odBoxOk 2
      ⟨8286, 8295, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_11 :
    b6r2b_02bb_odBoxOk 2
      ⟨8295, 8304, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_12 :
    b6r2b_02bb_odBoxOk 2
      ⟨8304, 8313, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_13 :
    b6r2b_02bb_odBoxOk 2
      ⟨8313, 8322, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_14 :
    b6r2b_02bb_odBoxOk 2
      ⟨8322, 8331, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_15 :
    b6r2b_02bb_odBoxOk 2
      ⟨8331, 8340, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_16 :
    b6r2b_02bb_odBoxOk 2
      ⟨8340, 8349, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_17 :
    b6r2b_02bb_odBoxOk 2
      ⟨8349, 8358, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_18 :
    b6r2b_02bb_odBoxOk 2
      ⟨8358, 8367, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_19 :
    b6r2b_02bb_odBoxOk 2
      ⟨8367, 8376, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_20 :
    b6r2b_02bb_odBoxOk 2
      ⟨4188, 4197, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_21 :
    b6r2b_02bb_odBoxOk 2
      ⟨4197, 4206, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_22 :
    b6r2b_02bb_odBoxOk 2
      ⟨4206, 4215, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_23 :
    b6r2b_02bb_odBoxOk 2
      ⟨4215, 4224, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_g0_24 :
    b6r2b_02bb_odBoxOk 2
      ⟨4224, 4233, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r2b_02bb_od2_g0_boxes : List OddFastBox :=
  [⟨4089, 4098, 1024, 45, 15, 1, false⟩, ⟨4098, 4107, 1024, 44, 17, 1, false⟩,
   ⟨8214, 8223, 2048, 50, 15, 1, false⟩, ⟨8223, 8232, 2048, 50, 15, 1, false⟩,
   ⟨8232, 8241, 2048, 50, 15, 1, false⟩, ⟨8241, 8250, 2048, 50, 15, 1, false⟩,
   ⟨8250, 8259, 2048, 50, 15, 1, false⟩, ⟨8259, 8268, 2048, 50, 15, 1, false⟩,
   ⟨8268, 8277, 2048, 50, 15, 1, false⟩, ⟨8277, 8286, 2048, 50, 15, 1, false⟩,
   ⟨8286, 8295, 2048, 50, 15, 1, false⟩, ⟨8295, 8304, 2048, 50, 15, 1, false⟩,
   ⟨8304, 8313, 2048, 50, 15, 1, false⟩, ⟨8313, 8322, 2048, 50, 15, 1, false⟩,
   ⟨8322, 8331, 2048, 50, 15, 1, false⟩, ⟨8331, 8340, 2048, 50, 15, 1, false⟩,
   ⟨8340, 8349, 2048, 50, 15, 1, false⟩, ⟨8349, 8358, 2048, 50, 15, 1, false⟩,
   ⟨8358, 8367, 2048, 50, 15, 1, false⟩, ⟨8367, 8376, 2048, 50, 15, 1, false⟩,
   ⟨4188, 4197, 1024, 44, 16, 1, false⟩, ⟨4197, 4206, 1024, 44, 15, 1, false⟩,
   ⟨4206, 4215, 1024, 44, 15, 1, false⟩, ⟨4215, 4224, 1024, 44, 15, 1, false⟩,
   ⟨4224, 4233, 1024, 44, 15, 1, false⟩]
private theorem b6r2b_02bb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 2 48 1 4233 1024 4089 1024 b6r2b_02bb_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od2_g0_24 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2b_02bb_od2_g0 :
    OnRect 20729 20736 55910 55920 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2b_02bb_alpha 48 1 2
        4089 1024 4233 1024) :=
  b6r2b_02bb_gOddSeg 2 4089 1024 (by decide) 4233 1024 (by decide)
    b6r2b_02bb_od2_g0_boxes rfl b6r2b_02bb_od2_g0_ok

private theorem b6r2b_02bb_od3_g0_0 :
    b6r2b_02bb_odBoxOk 3
      ⟨4664, 4671, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_1 :
    b6r2b_02bb_odBoxOk 3
      ⟨9342, 9349, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_2 :
    b6r2b_02bb_odBoxOk 3
      ⟨9349, 9356, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_3 :
    b6r2b_02bb_odBoxOk 3
      ⟨9356, 9363, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_4 :
    b6r2b_02bb_odBoxOk 3
      ⟨9363, 9370, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_5 :
    b6r2b_02bb_odBoxOk 3
      ⟨9370, 9377, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_6 :
    b6r2b_02bb_odBoxOk 3
      ⟨9377, 9384, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_7 :
    b6r2b_02bb_odBoxOk 3
      ⟨9384, 9391, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_8 :
    b6r2b_02bb_odBoxOk 3
      ⟨9391, 9398, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_9 :
    b6r2b_02bb_odBoxOk 3
      ⟨9398, 9405, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_10 :
    b6r2b_02bb_odBoxOk 3
      ⟨9405, 9412, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_11 :
    b6r2b_02bb_odBoxOk 3
      ⟨9412, 9419, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_12 :
    b6r2b_02bb_odBoxOk 3
      ⟨9419, 9426, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_13 :
    b6r2b_02bb_odBoxOk 3
      ⟨9426, 9433, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_14 :
    b6r2b_02bb_odBoxOk 3
      ⟨9433, 9440, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_15 :
    b6r2b_02bb_odBoxOk 3
      ⟨9440, 9447, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_16 :
    b6r2b_02bb_odBoxOk 3
      ⟨9447, 9454, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_17 :
    b6r2b_02bb_odBoxOk 3
      ⟨9454, 9461, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_18 :
    b6r2b_02bb_odBoxOk 3
      ⟨9461, 9468, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_19 :
    b6r2b_02bb_odBoxOk 3
      ⟨9468, 9475, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_20 :
    b6r2b_02bb_odBoxOk 3
      ⟨9475, 9482, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_21 :
    b6r2b_02bb_odBoxOk 3
      ⟨9482, 9489, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_22 :
    b6r2b_02bb_odBoxOk 3
      ⟨9489, 9496, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_23 :
    b6r2b_02bb_odBoxOk 3
      ⟨9496, 9503, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_24 :
    b6r2b_02bb_odBoxOk 3
      ⟨9503, 9517, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_25 :
    b6r2b_02bb_odBoxOk 3
      ⟨9517, 9531, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_26 :
    b6r2b_02bb_odBoxOk 3
      ⟨19062, 19083, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_g0_27 :
    b6r2b_02bb_odBoxOk 3
      ⟨19083, 19104, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r2b_02bb_od3_g0_boxes : List OddFastBox :=
  [⟨4664, 4671, 1024, 50, 17, 1, false⟩, ⟨9342, 9349, 2048, 50, 14, 1, false⟩,
   ⟨9349, 9356, 2048, 50, 14, 1, false⟩, ⟨9356, 9363, 2048, 50, 15, 1, false⟩,
   ⟨9363, 9370, 2048, 50, 15, 1, false⟩, ⟨9370, 9377, 2048, 50, 15, 1, false⟩,
   ⟨9377, 9384, 2048, 50, 15, 1, false⟩, ⟨9384, 9391, 2048, 50, 15, 1, false⟩,
   ⟨9391, 9398, 2048, 50, 15, 1, false⟩, ⟨9398, 9405, 2048, 50, 16, 1, false⟩,
   ⟨9405, 9412, 2048, 50, 16, 1, false⟩, ⟨9412, 9419, 2048, 50, 16, 1, false⟩,
   ⟨9419, 9426, 2048, 50, 16, 1, false⟩, ⟨9426, 9433, 2048, 50, 16, 1, false⟩,
   ⟨9433, 9440, 2048, 50, 16, 1, false⟩, ⟨9440, 9447, 2048, 50, 16, 1, false⟩,
   ⟨9447, 9454, 2048, 50, 16, 1, false⟩, ⟨9454, 9461, 2048, 50, 15, 1, false⟩,
   ⟨9461, 9468, 2048, 50, 15, 1, false⟩, ⟨9468, 9475, 2048, 50, 15, 1, false⟩,
   ⟨9475, 9482, 2048, 50, 15, 1, false⟩, ⟨9482, 9489, 2048, 50, 15, 1, false⟩,
   ⟨9489, 9496, 2048, 50, 15, 1, false⟩, ⟨9496, 9503, 2048, 50, 14, 1, false⟩,
   ⟨9503, 9517, 2048, 50, 17, 1, false⟩, ⟨9517, 9531, 2048, 50, 16, 1, false⟩,
   ⟨19062, 19083, 4096, 50, 14, 1, false⟩, ⟨19083, 19104, 4096, 50, 14, 1, false⟩]
private theorem b6r2b_02bb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 3 48 1 19104 4096 4664 1024 b6r2b_02bb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od3_g0_27 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2b_02bb_od3_g0 :
    OnRect 20729 20736 55910 55920 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2b_02bb_alpha 48 1 3
        4664 1024 19104 4096) :=
  b6r2b_02bb_gOddSeg 3 4664 1024 (by decide) 19104 4096 (by decide)
    b6r2b_02bb_od3_g0_boxes rfl b6r2b_02bb_od3_g0_ok

private theorem b6r2b_02bb_od4_g0_0 :
    b6r2b_02bb_odBoxOk 4
      ⟨1570, 1571, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od4_g0_1 :
    b6r2b_02bb_odBoxOk 4
      ⟨1571, 1572, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od4_g0_2 :
    b6r2b_02bb_odBoxOk 4
      ⟨1572, 1573, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od4_g0_3 :
    b6r2b_02bb_odBoxOk 4
      ⟨1573, 1574, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od4_g0_4 :
    b6r2b_02bb_odBoxOk 4
      ⟨787, 788, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od4_g0_5 :
    b6r2b_02bb_odBoxOk 4
      ⟨788, 789, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r2b_02bb_od4_g0_boxes : List OddFastBox :=
  [⟨1570, 1571, 256, 48, 14, 1, false⟩, ⟨1571, 1572, 256, 48, 14, 1, false⟩,
   ⟨1572, 1573, 256, 48, 14, 1, false⟩, ⟨1573, 1574, 256, 48, 14, 1, false⟩,
   ⟨787, 788, 128, 42, 16, 1, false⟩, ⟨788, 789, 128, 42, 14, 1, false⟩]
private theorem b6r2b_02bb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 4 48 1 789 128 1570 256 b6r2b_02bb_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od4_g0_5 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2b_02bb_od4_g0 :
    OnRect 20729 20736 55910 55920 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2b_02bb_alpha 48 1 4
        1570 256 789 128) :=
  b6r2b_02bb_gOddSeg 4 1570 256 (by decide) 789 128 (by decide)
    b6r2b_02bb_od4_g0_boxes rfl b6r2b_02bb_od4_g0_ok

private theorem b6r2b_02bb_od5_g0_0 :
    b6r2b_02bb_odBoxOk 5
      ⟨3551, 3553, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od5_g0_1 :
    b6r2b_02bb_odBoxOk 5
      ⟨3553, 3555, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od5_g0_2 :
    b6r2b_02bb_odBoxOk 5
      ⟨3555, 3557, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od5_g0_3 :
    b6r2b_02bb_odBoxOk 5
      ⟨3557, 3559, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od5_g0_4 :
    b6r2b_02bb_odBoxOk 5
      ⟨3559, 3561, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od5_g0_5 :
    b6r2b_02bb_odBoxOk 5
      ⟨3561, 3563, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od5_g0_6 :
    b6r2b_02bb_odBoxOk 5
      ⟨3563, 3567, 512, 42, 16, 1, false⟩ = true := by
  decide +kernel
private def b6r2b_02bb_od5_g0_boxes : List OddFastBox :=
  [⟨3551, 3553, 512, 48, 14, 1, false⟩, ⟨3553, 3555, 512, 48, 14, 1, false⟩,
   ⟨3555, 3557, 512, 48, 14, 1, false⟩, ⟨3557, 3559, 512, 48, 14, 1, false⟩,
   ⟨3559, 3561, 512, 48, 14, 1, false⟩, ⟨3561, 3563, 512, 48, 14, 1, false⟩,
   ⟨3563, 3567, 512, 42, 16, 1, false⟩]
private theorem b6r2b_02bb_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 5 48 1 3567 512 3551 512 b6r2b_02bb_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02bb_od5_g0_6 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2b_02bb_od5_g0 :
    OnRect 20729 20736 55910 55920 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2b_02bb_alpha 48 1 5
        3551 512 3567 512) :=
  b6r2b_02bb_gOddSeg 5 3551 512 (by decide) 3567 512 (by decide)
    b6r2b_02bb_od5_g0_boxes rfl b6r2b_02bb_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
