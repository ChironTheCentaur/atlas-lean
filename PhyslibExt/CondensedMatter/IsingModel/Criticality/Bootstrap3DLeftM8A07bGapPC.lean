/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A07bCore

/-!
# Tile-level gap boxes for `m8a_07b` (windows the parent `pcp105` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m8a_07b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m8a_07b_m11 m8a_07b_m12 m8a_07b_m22
      m8a_07b_m11Col m8a_07b_m12Col m8a_07b_m22Col
      m8a_07b_hsI m8a_07b_hσI m8a_07b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1030 1032 2475 2480 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_07b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8a_07b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m8a_07b_m11 m8a_07b_m12 m8a_07b_m22
    m8a_07b_m11Col m8a_07b_m12Col m8a_07b_m22Col
    (by decide) (by decide) (by decide) m8a_07b_mat_ok
    m8a_07b_m11Col_ok m8a_07b_m12Col_ok m8a_07b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m8a_07b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m8a_07b_pPos m8a_07b_pNeg
      m8a_07b_pPosCol m8a_07b_pNegCol
      1030 1032 2475 2480 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1030 1032 2475 2480 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_07b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m8a_07b_δ0I.Mem s35_scale
      (((2475 + 2480 - (1030 + 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m8a_07b_hδI.Mem s35_scale
      (((2480 - 2475 + (1032 - 1030) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8a_07b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8a_07b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m8a_07b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m8a_07b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8a_07b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m8a_07b_psi_ok
    m8a_07b_pPosCol_ok m8a_07b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m8a_07b_od0_g0_0 :
    m8a_07b_odBoxOk 0
      ⟨192, 195, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def m8a_07b_od0_g0_boxes : List OddFastBox :=
  [⟨192, 195, 64, 45, 11, 1, false⟩]
private theorem m8a_07b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_07b_pPos m8a_07b_pNeg m8a_07b_pPosCol m8a_07b_pNegCol
      1030 1032 2475 2480 2000 0 48 1 195 64 192 64 m8a_07b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_07b_od0_g0 :
    OnRect 1030 1032 2475 2480 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_07b_alpha 48 1 0
        192 64 195 64) :=
  m8a_07b_gOddSeg 0 192 64 (by decide) 195 64 (by decide)
    m8a_07b_od0_g0_boxes rfl m8a_07b_od0_g0_ok

private theorem m8a_07b_od1_g0_0 :
    m8a_07b_odBoxOk 1
      ⟨1024, 1045, 512, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od1_g0_1 :
    m8a_07b_odBoxOk 1
      ⟨1045, 1066, 512, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od1_g0_2 :
    m8a_07b_odBoxOk 1
      ⟨1066, 1087, 512, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od1_g0_3 :
    m8a_07b_odBoxOk 1
      ⟨1087, 1108, 512, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od1_g0_4 :
    m8a_07b_odBoxOk 1
      ⟨1108, 1129, 512, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od1_g0_5 :
    m8a_07b_odBoxOk 1
      ⟨1129, 1150, 512, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od1_g0_6 :
    m8a_07b_odBoxOk 1
      ⟨1150, 1171, 512, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od1_g0_7 :
    m8a_07b_odBoxOk 1
      ⟨1171, 1192, 512, 46, 11, 1, true⟩ = true := by
  decide +kernel
private def m8a_07b_od1_g0_boxes : List OddFastBox :=
  [⟨1024, 1045, 512, 46, 13, 4, true⟩, ⟨1045, 1066, 512, 46, 13, 4, true⟩,
   ⟨1066, 1087, 512, 46, 14, 1, true⟩, ⟨1087, 1108, 512, 46, 13, 1, true⟩,
   ⟨1108, 1129, 512, 46, 12, 1, true⟩, ⟨1129, 1150, 512, 46, 12, 1, true⟩,
   ⟨1150, 1171, 512, 46, 11, 1, true⟩, ⟨1171, 1192, 512, 46, 11, 1, true⟩]
private theorem m8a_07b_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_07b_pPos m8a_07b_pNeg m8a_07b_pPosCol m8a_07b_pNegCol
      1030 1032 2475 2480 2000 1 48 1 1192 512 1024 512 m8a_07b_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od1_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od1_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od1_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od1_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od1_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_07b_od1_g0 :
    OnRect 1030 1032 2475 2480 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_07b_alpha 48 1 1
        1024 512 1192 512) :=
  m8a_07b_gOddSeg 1 1024 512 (by decide) 1192 512 (by decide)
    m8a_07b_od1_g0_boxes rfl m8a_07b_od1_g0_ok

private theorem m8a_07b_od2_g0_0 :
    m8a_07b_odBoxOk 2
      ⟨1627, 1659, 512, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_1 :
    m8a_07b_odBoxOk 2
      ⟨1659, 1675, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_2 :
    m8a_07b_odBoxOk 2
      ⟨1675, 1691, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_3 :
    m8a_07b_odBoxOk 2
      ⟨1691, 1707, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_4 :
    m8a_07b_odBoxOk 2
      ⟨1707, 1715, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_5 :
    m8a_07b_odBoxOk 2
      ⟨1715, 1723, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_6 :
    m8a_07b_odBoxOk 2
      ⟨1723, 1731, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_7 :
    m8a_07b_odBoxOk 2
      ⟨1731, 1739, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_8 :
    m8a_07b_odBoxOk 2
      ⟨1739, 1747, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_9 :
    m8a_07b_odBoxOk 2
      ⟨1747, 1755, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_10 :
    m8a_07b_odBoxOk 2
      ⟨1755, 1771, 512, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_11 :
    m8a_07b_odBoxOk 2
      ⟨1771, 1787, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_12 :
    m8a_07b_odBoxOk 2
      ⟨1787, 1803, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_13 :
    m8a_07b_odBoxOk 2
      ⟨1803, 1811, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_14 :
    m8a_07b_odBoxOk 2
      ⟨1811, 1827, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_15 :
    m8a_07b_odBoxOk 2
      ⟨1827, 1843, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_16 :
    m8a_07b_odBoxOk 2
      ⟨1843, 1859, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_17 :
    m8a_07b_odBoxOk 2
      ⟨1859, 1875, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_18 :
    m8a_07b_odBoxOk 2
      ⟨1875, 1891, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_19 :
    m8a_07b_odBoxOk 2
      ⟨1891, 1907, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_20 :
    m8a_07b_odBoxOk 2
      ⟨1907, 1923, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_21 :
    m8a_07b_odBoxOk 2
      ⟨1923, 1939, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_22 :
    m8a_07b_odBoxOk 2
      ⟨1939, 1955, 512, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_23 :
    m8a_07b_odBoxOk 2
      ⟨1955, 1971, 512, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_24 :
    m8a_07b_odBoxOk 2
      ⟨1971, 2003, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_25 :
    m8a_07b_odBoxOk 2
      ⟨2003, 2035, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_26 :
    m8a_07b_odBoxOk 2
      ⟨2035, 2067, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_27 :
    m8a_07b_odBoxOk 2
      ⟨2067, 2099, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_28 :
    m8a_07b_odBoxOk 2
      ⟨2099, 2131, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_29 :
    m8a_07b_odBoxOk 2
      ⟨2131, 2163, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_30 :
    m8a_07b_odBoxOk 2
      ⟨2163, 2195, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_31 :
    m8a_07b_odBoxOk 2
      ⟨2195, 2227, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_32 :
    m8a_07b_odBoxOk 2
      ⟨2227, 2259, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_33 :
    m8a_07b_odBoxOk 2
      ⟨2259, 2291, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_34 :
    m8a_07b_odBoxOk 2
      ⟨2291, 2323, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_35 :
    m8a_07b_odBoxOk 2
      ⟨2323, 2355, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_36 :
    m8a_07b_odBoxOk 2
      ⟨2355, 2387, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_37 :
    m8a_07b_odBoxOk 2
      ⟨2387, 2403, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_38 :
    m8a_07b_odBoxOk 2
      ⟨2403, 2419, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_39 :
    m8a_07b_odBoxOk 2
      ⟨2419, 2435, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_40 :
    m8a_07b_odBoxOk 2
      ⟨2435, 2451, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_41 :
    m8a_07b_odBoxOk 2
      ⟨2451, 2467, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_42 :
    m8a_07b_odBoxOk 2
      ⟨2467, 2483, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_43 :
    m8a_07b_odBoxOk 2
      ⟨2483, 2515, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_44 :
    m8a_07b_odBoxOk 2
      ⟨2515, 2547, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_45 :
    m8a_07b_odBoxOk 2
      ⟨2547, 2571, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od2_g0_46 :
    m8a_07b_odBoxOk 2
      ⟨2571, 2595, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m8a_07b_od2_g0_boxes : List OddFastBox :=
  [⟨1627, 1659, 512, 45, 14, 4, true⟩, ⟨1659, 1675, 512, 45, 12, 1, true⟩,
   ⟨1675, 1691, 512, 45, 13, 1, true⟩, ⟨1691, 1707, 512, 45, 15, 1, true⟩,
   ⟨1707, 1715, 512, 45, 13, 1, true⟩, ⟨1715, 1723, 512, 45, 14, 1, true⟩,
   ⟨1723, 1731, 512, 45, 14, 1, true⟩, ⟨1731, 1739, 512, 45, 14, 1, true⟩,
   ⟨1739, 1747, 512, 45, 14, 1, true⟩, ⟨1747, 1755, 512, 45, 13, 1, true⟩,
   ⟨1755, 1771, 512, 45, 14, 4, true⟩, ⟨1771, 1787, 512, 45, 14, 1, true⟩,
   ⟨1787, 1803, 512, 45, 13, 1, true⟩, ⟨1803, 1811, 512, 45, 12, 1, false⟩,
   ⟨1811, 1827, 512, 45, 14, 1, false⟩, ⟨1827, 1843, 512, 45, 12, 1, false⟩,
   ⟨1843, 1859, 512, 45, 12, 1, false⟩, ⟨1859, 1875, 512, 45, 11, 1, false⟩,
   ⟨1875, 1891, 512, 45, 11, 1, false⟩, ⟨1891, 1907, 512, 45, 11, 1, false⟩,
   ⟨1907, 1923, 512, 45, 11, 1, false⟩, ⟨1923, 1939, 512, 45, 11, 1, false⟩,
   ⟨1939, 1955, 512, 45, 10, 1, false⟩, ⟨1955, 1971, 512, 45, 10, 1, false⟩,
   ⟨1971, 2003, 512, 45, 12, 1, false⟩, ⟨2003, 2035, 512, 45, 12, 1, false⟩,
   ⟨2035, 2067, 512, 45, 11, 1, false⟩, ⟨2067, 2099, 512, 44, 11, 1, false⟩,
   ⟨2099, 2131, 512, 44, 11, 1, false⟩, ⟨2131, 2163, 512, 44, 11, 1, false⟩,
   ⟨2163, 2195, 512, 44, 11, 1, false⟩, ⟨2195, 2227, 512, 44, 11, 1, false⟩,
   ⟨2227, 2259, 512, 44, 11, 1, false⟩, ⟨2259, 2291, 512, 44, 11, 1, false⟩,
   ⟨2291, 2323, 512, 44, 12, 1, false⟩, ⟨2323, 2355, 512, 44, 12, 1, false⟩,
   ⟨2355, 2387, 512, 44, 13, 1, false⟩, ⟨2387, 2403, 512, 44, 11, 1, false⟩,
   ⟨2403, 2419, 512, 44, 11, 1, false⟩, ⟨2419, 2435, 512, 44, 11, 1, false⟩,
   ⟨2435, 2451, 512, 44, 11, 1, false⟩, ⟨2451, 2467, 512, 44, 11, 1, false⟩,
   ⟨2467, 2483, 512, 44, 11, 1, false⟩, ⟨2483, 2515, 512, 44, 13, 1, false⟩,
   ⟨2515, 2547, 512, 44, 12, 1, false⟩, ⟨2547, 2571, 512, 44, 11, 1, false⟩,
   ⟨2571, 2595, 512, 43, 10, 1, false⟩]
private theorem m8a_07b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_07b_pPos m8a_07b_pNeg m8a_07b_pPosCol m8a_07b_pNegCol
      1030 1032 2475 2480 2000 2 48 1 2595 512 1627 512 m8a_07b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od2_g0_46 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_07b_od2_g0 :
    OnRect 1030 1032 2475 2480 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_07b_alpha 48 1 2
        1627 512 2595 512) :=
  m8a_07b_gOddSeg 2 1627 512 (by decide) 2595 512 (by decide)
    m8a_07b_od2_g0_boxes rfl m8a_07b_od2_g0_ok

private theorem m8a_07b_od3_g0_0 :
    m8a_07b_odBoxOk 3
      ⟨256, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private def m8a_07b_od3_g0_boxes : List OddFastBox :=
  [⟨256, 259, 64, 44, 14, 1, true⟩]
private theorem m8a_07b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_07b_pPos m8a_07b_pNeg m8a_07b_pPosCol m8a_07b_pNegCol
      1030 1032 2475 2480 2000 3 48 1 259 64 256 64 m8a_07b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_07b_od3_g0 :
    OnRect 1030 1032 2475 2480 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_07b_alpha 48 1 3
        256 64 259 64) :=
  m8a_07b_gOddSeg 3 256 64 (by decide) 259 64 (by decide)
    m8a_07b_od3_g0_boxes rfl m8a_07b_od3_g0_ok

private theorem m8a_07b_od3_g1_0 :
    m8a_07b_odBoxOk 3
      ⟨4219, 4283, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_1 :
    m8a_07b_odBoxOk 3
      ⟨4283, 4347, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_2 :
    m8a_07b_odBoxOk 3
      ⟨4347, 4379, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_3 :
    m8a_07b_odBoxOk 3
      ⟨4379, 4411, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_4 :
    m8a_07b_odBoxOk 3
      ⟨4411, 4443, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_5 :
    m8a_07b_odBoxOk 3
      ⟨4443, 4475, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_6 :
    m8a_07b_odBoxOk 3
      ⟨4475, 4507, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_7 :
    m8a_07b_odBoxOk 3
      ⟨4507, 4539, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_8 :
    m8a_07b_odBoxOk 3
      ⟨4539, 4571, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_9 :
    m8a_07b_odBoxOk 3
      ⟨4571, 4603, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_10 :
    m8a_07b_odBoxOk 3
      ⟨4603, 4635, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_11 :
    m8a_07b_odBoxOk 3
      ⟨4635, 4651, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_12 :
    m8a_07b_odBoxOk 3
      ⟨4651, 4667, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_13 :
    m8a_07b_odBoxOk 3
      ⟨4667, 4683, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_14 :
    m8a_07b_odBoxOk 3
      ⟨4683, 4699, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_15 :
    m8a_07b_odBoxOk 3
      ⟨4699, 4715, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_16 :
    m8a_07b_odBoxOk 3
      ⟨4715, 4731, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_17 :
    m8a_07b_odBoxOk 3
      ⟨4731, 4747, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_18 :
    m8a_07b_odBoxOk 3
      ⟨4747, 4763, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_19 :
    m8a_07b_odBoxOk 3
      ⟨4763, 4779, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_20 :
    m8a_07b_odBoxOk 3
      ⟨4779, 4811, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_21 :
    m8a_07b_odBoxOk 3
      ⟨4811, 4843, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_22 :
    m8a_07b_odBoxOk 3
      ⟨4843, 4875, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_23 :
    m8a_07b_odBoxOk 3
      ⟨4875, 4907, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_24 :
    m8a_07b_odBoxOk 3
      ⟨4907, 4939, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_25 :
    m8a_07b_odBoxOk 3
      ⟨4939, 4971, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_26 :
    m8a_07b_odBoxOk 3
      ⟨4971, 5003, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_27 :
    m8a_07b_odBoxOk 3
      ⟨5003, 5035, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od3_g1_28 :
    m8a_07b_odBoxOk 3
      ⟨5035, 5067, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m8a_07b_od3_g1_boxes : List OddFastBox :=
  [⟨4219, 4283, 1024, 44, 14, 1, true⟩, ⟨4283, 4347, 1024, 44, 15, 1, true⟩,
   ⟨4347, 4379, 1024, 44, 11, 1, true⟩, ⟨4379, 4411, 1024, 44, 11, 1, true⟩,
   ⟨4411, 4443, 1024, 44, 12, 1, true⟩, ⟨4443, 4475, 1024, 44, 12, 1, true⟩,
   ⟨4475, 4507, 1024, 44, 12, 1, true⟩, ⟨4507, 4539, 1024, 44, 12, 1, true⟩,
   ⟨4539, 4571, 1024, 44, 12, 1, true⟩, ⟨4571, 4603, 1024, 44, 13, 1, true⟩,
   ⟨4603, 4635, 1024, 44, 13, 1, true⟩, ⟨4635, 4651, 1024, 44, 12, 1, false⟩,
   ⟨4651, 4667, 1024, 44, 12, 1, false⟩, ⟨4667, 4683, 1024, 44, 12, 1, false⟩,
   ⟨4683, 4699, 1024, 44, 12, 1, false⟩, ⟨4699, 4715, 1024, 44, 12, 1, false⟩,
   ⟨4715, 4731, 1024, 44, 12, 1, false⟩, ⟨4731, 4747, 1024, 44, 12, 1, false⟩,
   ⟨4747, 4763, 1024, 44, 12, 1, false⟩, ⟨4763, 4779, 1024, 44, 12, 1, false⟩,
   ⟨4779, 4811, 1024, 44, 14, 1, false⟩, ⟨4811, 4843, 1024, 44, 13, 1, false⟩,
   ⟨4843, 4875, 1024, 44, 12, 1, false⟩, ⟨4875, 4907, 1024, 44, 12, 1, false⟩,
   ⟨4907, 4939, 1024, 44, 11, 1, false⟩, ⟨4939, 4971, 1024, 44, 11, 1, false⟩,
   ⟨4971, 5003, 1024, 44, 11, 1, false⟩, ⟨5003, 5035, 1024, 44, 10, 1, false⟩,
   ⟨5035, 5067, 1024, 44, 10, 1, false⟩]
private theorem m8a_07b_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_07b_pPos m8a_07b_pNeg m8a_07b_pPosCol m8a_07b_pNegCol
      1030 1032 2475 2480 2000 3 48 1 5067 1024 4219 1024 m8a_07b_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od3_g1_28 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_07b_od3_g1 :
    OnRect 1030 1032 2475 2480 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_07b_alpha 48 1 3
        4219 1024 5067 1024) :=
  m8a_07b_gOddSeg 3 4219 1024 (by decide) 5067 1024 (by decide)
    m8a_07b_od3_g1_boxes rfl m8a_07b_od3_g1_ok

private theorem m8a_07b_od4_g0_0 :
    m8a_07b_odBoxOk 4
      ⟨2920, 2937, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od4_g0_1 :
    m8a_07b_odBoxOk 4
      ⟨2937, 2954, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od4_g0_2 :
    m8a_07b_odBoxOk 4
      ⟨2954, 2971, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od4_g0_3 :
    m8a_07b_odBoxOk 4
      ⟨2971, 2988, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od4_g0_4 :
    m8a_07b_odBoxOk 4
      ⟨2988, 3005, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od4_g0_5 :
    m8a_07b_odBoxOk 4
      ⟨3005, 3022, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od4_g0_6 :
    m8a_07b_odBoxOk 4
      ⟨3022, 3039, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od4_g0_7 :
    m8a_07b_odBoxOk 4
      ⟨3039, 3056, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m8a_07b_od4_g0_boxes : List OddFastBox :=
  [⟨2920, 2937, 512, 43, 10, 1, false⟩, ⟨2937, 2954, 512, 43, 11, 1, false⟩,
   ⟨2954, 2971, 512, 43, 11, 1, false⟩, ⟨2971, 2988, 512, 43, 11, 1, false⟩,
   ⟨2988, 3005, 512, 43, 11, 1, false⟩, ⟨3005, 3022, 512, 43, 11, 1, false⟩,
   ⟨3022, 3039, 512, 43, 10, 1, false⟩, ⟨3039, 3056, 512, 43, 10, 1, false⟩]
private theorem m8a_07b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_07b_pPos m8a_07b_pNeg m8a_07b_pPosCol m8a_07b_pNegCol
      1030 1032 2475 2480 2000 4 48 1 3056 512 2920 512 m8a_07b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_07b_od4_g0 :
    OnRect 1030 1032 2475 2480 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_07b_alpha 48 1 4
        2920 512 3056 512) :=
  m8a_07b_gOddSeg 4 2920 512 (by decide) 3056 512 (by decide)
    m8a_07b_od4_g0_boxes rfl m8a_07b_od4_g0_ok

private theorem m8a_07b_od5_g0_0 :
    m8a_07b_odBoxOk 5
      ⟨6495, 6527, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od5_g0_1 :
    m8a_07b_odBoxOk 5
      ⟨6527, 6559, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od5_g0_2 :
    m8a_07b_odBoxOk 5
      ⟨6559, 6591, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od5_g0_3 :
    m8a_07b_odBoxOk 5
      ⟨6591, 6623, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od5_g0_4 :
    m8a_07b_odBoxOk 5
      ⟨6623, 6655, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od5_g0_5 :
    m8a_07b_odBoxOk 5
      ⟨6655, 6687, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od5_g0_6 :
    m8a_07b_odBoxOk 5
      ⟨6687, 6719, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07b_od5_g0_7 :
    m8a_07b_odBoxOk 5
      ⟨6719, 6751, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m8a_07b_od5_g0_boxes : List OddFastBox :=
  [⟨6495, 6527, 1024, 42, 11, 1, true⟩, ⟨6527, 6559, 1024, 42, 12, 1, true⟩,
   ⟨6559, 6591, 1024, 42, 12, 1, true⟩, ⟨6591, 6623, 1024, 42, 12, 1, true⟩,
   ⟨6623, 6655, 1024, 42, 12, 1, true⟩, ⟨6655, 6687, 1024, 42, 11, 1, true⟩,
   ⟨6687, 6719, 1024, 42, 11, 1, false⟩, ⟨6719, 6751, 1024, 42, 11, 1, false⟩]
private theorem m8a_07b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_07b_pPos m8a_07b_pNeg m8a_07b_pPosCol m8a_07b_pNegCol
      1030 1032 2475 2480 2000 5 48 1 6751 1024 6495 1024 m8a_07b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_07b_od5_g0 :
    OnRect 1030 1032 2475 2480 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_07b_alpha 48 1 5
        6495 1024 6751 1024) :=
  m8a_07b_gOddSeg 5 6495 1024 (by decide) 6751 1024 (by decide)
    m8a_07b_od5_g0_boxes rfl m8a_07b_od5_g0_ok

private theorem m8a_07b_od6_g0_0 :
    m8a_07b_odBoxOk 6
      ⟨7409, 7441, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od6_g0_1 :
    m8a_07b_odBoxOk 6
      ⟨7441, 7473, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od6_g0_2 :
    m8a_07b_odBoxOk 6
      ⟨7473, 7505, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od6_g0_3 :
    m8a_07b_odBoxOk 6
      ⟨7505, 7537, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od6_g0_4 :
    m8a_07b_odBoxOk 6
      ⟨7537, 7569, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od6_g0_5 :
    m8a_07b_odBoxOk 6
      ⟨7569, 7601, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od6_g0_6 :
    m8a_07b_odBoxOk 6
      ⟨7601, 7633, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07b_od6_g0_7 :
    m8a_07b_odBoxOk 6
      ⟨7633, 7665, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private def m8a_07b_od6_g0_boxes : List OddFastBox :=
  [⟨7409, 7441, 1024, 41, 11, 1, true⟩, ⟨7441, 7473, 1024, 41, 11, 1, true⟩,
   ⟨7473, 7505, 1024, 41, 11, 1, true⟩, ⟨7505, 7537, 1024, 41, 11, 1, true⟩,
   ⟨7537, 7569, 1024, 41, 11, 1, true⟩, ⟨7569, 7601, 1024, 41, 11, 1, true⟩,
   ⟨7601, 7633, 1024, 41, 11, 1, true⟩, ⟨7633, 7665, 1024, 41, 11, 1, true⟩]
private theorem m8a_07b_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_07b_pPos m8a_07b_pNeg m8a_07b_pPosCol m8a_07b_pNegCol
      1030 1032 2475 2480 2000 6 48 1 7665 1024 7409 1024 m8a_07b_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_07b_od6_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_07b_od6_g0 :
    OnRect 1030 1032 2475 2480 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_07b_alpha 48 1 6
        7409 1024 7665 1024) :=
  m8a_07b_gOddSeg 6 7409 1024 (by decide) 7665 1024 (by decide)
    m8a_07b_od6_g0_boxes rfl m8a_07b_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
