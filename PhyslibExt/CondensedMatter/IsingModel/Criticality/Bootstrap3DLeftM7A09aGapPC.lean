/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A09aCore

/-!
# Tile-level gap boxes for `m7a_09a` (windows the parent `pcp083` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_09a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_09a_m11 m7a_09a_m12 m7a_09a_m22
      m7a_09a_m11Col m7a_09a_m12Col m7a_09a_m22Col
      m7a_09a_hsI m7a_09a_hσI m7a_09a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2490 2495 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_09a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_09a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_09a_m11 m7a_09a_m12 m7a_09a_m22
    m7a_09a_m11Col m7a_09a_m12Col m7a_09a_m22Col
    (by decide) (by decide) (by decide) m7a_09a_mat_ok
    m7a_09a_m11Col_ok m7a_09a_m12Col_ok m7a_09a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_09a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_09a_pPos m7a_09a_pNeg
      m7a_09a_pPosCol m7a_09a_pNegCol
      1024 1027 2490 2495 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2490 2495 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_09a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_09a_δ0I.Mem s35_scale
      (((2490 + 2495 - (1024 + 1027) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_09a_hδI.Mem s35_scale
      (((2495 - 2490 + (1027 - 1024) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_09a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_09a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_09a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_09a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_09a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_09a_psi_ok
    m7a_09a_pPosCol_ok m7a_09a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_09a_od0_g0_0 :
    m7a_09a_odBoxOk 0
      ⟨96, 97, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_09a_od0_g0_boxes : List OddFastBox :=
  [⟨96, 97, 32, 45, 11, 1, false⟩]
private theorem m7a_09a_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_09a_pPos m7a_09a_pNeg m7a_09a_pPosCol m7a_09a_pNegCol
      1024 1027 2490 2495 2000 0 48 1 97 32 96 32 m7a_09a_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_09a_od0_g0 :
    OnRect 1024 1027 2490 2495 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_09a_alpha 48 1 0
        96 32 97 32) :=
  m7a_09a_gOddSeg 0 96 32 (by decide) 97 32 (by decide)
    m7a_09a_od0_g0_boxes rfl m7a_09a_od0_g0_ok

private theorem m7a_09a_od1_g0_0 :
    m7a_09a_odBoxOk 1
      ⟨256, 259, 128, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od1_g0_1 :
    m7a_09a_odBoxOk 1
      ⟨259, 262, 128, 46, 12, 1, true⟩ = true := by
  decide +kernel
private def m7a_09a_od1_g0_boxes : List OddFastBox :=
  [⟨256, 259, 128, 46, 13, 1, true⟩, ⟨259, 262, 128, 46, 12, 1, true⟩]
private theorem m7a_09a_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_09a_pPos m7a_09a_pNeg m7a_09a_pPosCol m7a_09a_pNegCol
      1024 1027 2490 2495 2000 1 48 1 262 128 256 128 m7a_09a_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od1_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_09a_od1_g0 :
    OnRect 1024 1027 2490 2495 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_09a_alpha 48 1 1
        256 128 262 128) :=
  m7a_09a_gOddSeg 1 256 128 (by decide) 262 128 (by decide)
    m7a_09a_od1_g0_boxes rfl m7a_09a_od1_g0_ok

private theorem m7a_09a_od2_g0_0 :
    m7a_09a_odBoxOk 2
      ⟨1667, 1683, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_1 :
    m7a_09a_odBoxOk 2
      ⟨1683, 1699, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_2 :
    m7a_09a_odBoxOk 2
      ⟨1699, 1715, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_3 :
    m7a_09a_odBoxOk 2
      ⟨1715, 1731, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_4 :
    m7a_09a_odBoxOk 2
      ⟨1731, 1739, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_5 :
    m7a_09a_odBoxOk 2
      ⟨1739, 1747, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_6 :
    m7a_09a_odBoxOk 2
      ⟨1747, 1755, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_7 :
    m7a_09a_odBoxOk 2
      ⟨1755, 1763, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_8 :
    m7a_09a_odBoxOk 2
      ⟨1763, 1771, 512, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_9 :
    m7a_09a_odBoxOk 2
      ⟨1771, 1779, 512, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_10 :
    m7a_09a_odBoxOk 2
      ⟨1779, 1787, 512, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_11 :
    m7a_09a_odBoxOk 2
      ⟨1787, 1795, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_12 :
    m7a_09a_odBoxOk 2
      ⟨1795, 1799, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_13 :
    m7a_09a_odBoxOk 2
      ⟨1799, 1803, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_14 :
    m7a_09a_odBoxOk 2
      ⟨1803, 1811, 512, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_15 :
    m7a_09a_odBoxOk 2
      ⟨1811, 1819, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_16 :
    m7a_09a_odBoxOk 2
      ⟨1819, 1827, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_17 :
    m7a_09a_odBoxOk 2
      ⟨1827, 1835, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_18 :
    m7a_09a_odBoxOk 2
      ⟨1835, 1843, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_19 :
    m7a_09a_odBoxOk 2
      ⟨1843, 1851, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_20 :
    m7a_09a_odBoxOk 2
      ⟨1851, 1859, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_21 :
    m7a_09a_odBoxOk 2
      ⟨1859, 1867, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_22 :
    m7a_09a_odBoxOk 2
      ⟨1867, 1875, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_23 :
    m7a_09a_odBoxOk 2
      ⟨1875, 1891, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_24 :
    m7a_09a_odBoxOk 2
      ⟨1891, 1907, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_25 :
    m7a_09a_odBoxOk 2
      ⟨1907, 1923, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_26 :
    m7a_09a_odBoxOk 2
      ⟨1923, 1939, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_27 :
    m7a_09a_odBoxOk 2
      ⟨1939, 1955, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_28 :
    m7a_09a_odBoxOk 2
      ⟨1955, 1971, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_29 :
    m7a_09a_odBoxOk 2
      ⟨1971, 1987, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_30 :
    m7a_09a_odBoxOk 2
      ⟨1987, 2003, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_31 :
    m7a_09a_odBoxOk 2
      ⟨2003, 2019, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_32 :
    m7a_09a_odBoxOk 2
      ⟨2019, 2035, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_33 :
    m7a_09a_odBoxOk 2
      ⟨2035, 2051, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_34 :
    m7a_09a_odBoxOk 2
      ⟨2051, 2067, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_35 :
    m7a_09a_odBoxOk 2
      ⟨2067, 2083, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_36 :
    m7a_09a_odBoxOk 2
      ⟨2083, 2099, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_37 :
    m7a_09a_odBoxOk 2
      ⟨2099, 2115, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_38 :
    m7a_09a_odBoxOk 2
      ⟨2115, 2131, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_39 :
    m7a_09a_odBoxOk 2
      ⟨2131, 2147, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_40 :
    m7a_09a_odBoxOk 2
      ⟨2147, 2163, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_41 :
    m7a_09a_odBoxOk 2
      ⟨2163, 2179, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_42 :
    m7a_09a_odBoxOk 2
      ⟨2179, 2195, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_43 :
    m7a_09a_odBoxOk 2
      ⟨2195, 2211, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_44 :
    m7a_09a_odBoxOk 2
      ⟨2211, 2227, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_45 :
    m7a_09a_odBoxOk 2
      ⟨2227, 2243, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_46 :
    m7a_09a_odBoxOk 2
      ⟨2243, 2259, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_47 :
    m7a_09a_odBoxOk 2
      ⟨2259, 2275, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_48 :
    m7a_09a_odBoxOk 2
      ⟨2275, 2291, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_49 :
    m7a_09a_odBoxOk 2
      ⟨2291, 2307, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_50 :
    m7a_09a_odBoxOk 2
      ⟨2307, 2323, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_51 :
    m7a_09a_odBoxOk 2
      ⟨2323, 2339, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_52 :
    m7a_09a_odBoxOk 2
      ⟨2339, 2355, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_53 :
    m7a_09a_odBoxOk 2
      ⟨2355, 2371, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_54 :
    m7a_09a_odBoxOk 2
      ⟨2371, 2387, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_55 :
    m7a_09a_odBoxOk 2
      ⟨2387, 2403, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_56 :
    m7a_09a_odBoxOk 2
      ⟨2403, 2419, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od2_g0_57 :
    m7a_09a_odBoxOk 2
      ⟨2419, 2443, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_09a_od2_g0_boxes : List OddFastBox :=
  [⟨1667, 1683, 512, 45, 12, 1, true⟩, ⟨1683, 1699, 512, 45, 13, 1, true⟩,
   ⟨1699, 1715, 512, 45, 13, 1, true⟩, ⟨1715, 1731, 512, 45, 15, 1, true⟩,
   ⟨1731, 1739, 512, 45, 13, 1, true⟩, ⟨1739, 1747, 512, 45, 14, 1, true⟩,
   ⟨1747, 1755, 512, 45, 15, 1, true⟩, ⟨1755, 1763, 512, 45, 15, 1, true⟩,
   ⟨1763, 1771, 512, 45, 17, 1, true⟩, ⟨1771, 1779, 512, 45, 17, 1, true⟩,
   ⟨1779, 1787, 512, 45, 16, 1, true⟩, ⟨1787, 1795, 512, 45, 15, 1, true⟩,
   ⟨1795, 1799, 512, 45, 14, 1, false⟩, ⟨1799, 1803, 512, 45, 13, 1, false⟩,
   ⟨1803, 1811, 512, 45, 17, 1, false⟩, ⟨1811, 1819, 512, 45, 14, 1, false⟩,
   ⟨1819, 1827, 512, 45, 13, 1, false⟩, ⟨1827, 1835, 512, 45, 13, 1, false⟩,
   ⟨1835, 1843, 512, 45, 13, 1, false⟩, ⟨1843, 1851, 512, 45, 13, 1, false⟩,
   ⟨1851, 1859, 512, 45, 12, 1, false⟩, ⟨1859, 1867, 512, 45, 12, 1, false⟩,
   ⟨1867, 1875, 512, 45, 12, 1, false⟩, ⟨1875, 1891, 512, 45, 14, 1, false⟩,
   ⟨1891, 1907, 512, 45, 13, 1, false⟩, ⟨1907, 1923, 512, 45, 12, 1, false⟩,
   ⟨1923, 1939, 512, 45, 12, 1, false⟩, ⟨1939, 1955, 512, 45, 12, 1, false⟩,
   ⟨1955, 1971, 512, 45, 12, 1, false⟩, ⟨1971, 1987, 512, 45, 11, 1, false⟩,
   ⟨1987, 2003, 512, 45, 11, 1, false⟩, ⟨2003, 2019, 512, 45, 11, 1, false⟩,
   ⟨2019, 2035, 512, 45, 11, 1, false⟩, ⟨2035, 2051, 512, 45, 11, 1, false⟩,
   ⟨2051, 2067, 512, 44, 11, 1, false⟩, ⟨2067, 2083, 512, 44, 11, 1, false⟩,
   ⟨2083, 2099, 512, 44, 11, 1, false⟩, ⟨2099, 2115, 512, 44, 11, 1, false⟩,
   ⟨2115, 2131, 512, 44, 11, 1, false⟩, ⟨2131, 2147, 512, 44, 11, 1, false⟩,
   ⟨2147, 2163, 512, 44, 11, 1, false⟩, ⟨2163, 2179, 512, 44, 11, 1, false⟩,
   ⟨2179, 2195, 512, 44, 11, 1, false⟩, ⟨2195, 2211, 512, 44, 11, 1, false⟩,
   ⟨2211, 2227, 512, 44, 11, 1, false⟩, ⟨2227, 2243, 512, 44, 11, 1, false⟩,
   ⟨2243, 2259, 512, 44, 11, 1, false⟩, ⟨2259, 2275, 512, 44, 11, 1, false⟩,
   ⟨2275, 2291, 512, 44, 11, 1, false⟩, ⟨2291, 2307, 512, 44, 11, 1, false⟩,
   ⟨2307, 2323, 512, 44, 11, 1, false⟩, ⟨2323, 2339, 512, 44, 11, 1, false⟩,
   ⟨2339, 2355, 512, 44, 11, 1, false⟩, ⟨2355, 2371, 512, 44, 11, 1, false⟩,
   ⟨2371, 2387, 512, 44, 11, 1, false⟩, ⟨2387, 2403, 512, 44, 11, 1, false⟩,
   ⟨2403, 2419, 512, 44, 11, 1, false⟩, ⟨2419, 2443, 512, 44, 11, 1, false⟩]
private theorem m7a_09a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_09a_pPos m7a_09a_pNeg m7a_09a_pPosCol m7a_09a_pNegCol
      1024 1027 2490 2495 2000 2 48 1 2443 512 1667 512 m7a_09a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od2_g0_57 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_09a_od2_g0 :
    OnRect 1024 1027 2490 2495 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_09a_alpha 48 1 2
        1667 512 2443 512) :=
  m7a_09a_gOddSeg 2 1667 512 (by decide) 2443 512 (by decide)
    m7a_09a_od2_g0_boxes rfl m7a_09a_od2_g0_ok

private theorem m7a_09a_od3_g0_0 :
    m7a_09a_odBoxOk 3
      ⟨2149, 2165, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_1 :
    m7a_09a_odBoxOk 3
      ⟨2165, 2181, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_2 :
    m7a_09a_odBoxOk 3
      ⟨2181, 2197, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_3 :
    m7a_09a_odBoxOk 3
      ⟨2197, 2213, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_4 :
    m7a_09a_odBoxOk 3
      ⟨2213, 2229, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_5 :
    m7a_09a_odBoxOk 3
      ⟨2229, 2245, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_6 :
    m7a_09a_odBoxOk 3
      ⟨2245, 2261, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_7 :
    m7a_09a_odBoxOk 3
      ⟨2261, 2277, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_8 :
    m7a_09a_odBoxOk 3
      ⟨2277, 2293, 512, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_9 :
    m7a_09a_odBoxOk 3
      ⟨2293, 2309, 512, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_10 :
    m7a_09a_odBoxOk 3
      ⟨2309, 2317, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_11 :
    m7a_09a_odBoxOk 3
      ⟨2317, 2325, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_12 :
    m7a_09a_odBoxOk 3
      ⟨2325, 2333, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_13 :
    m7a_09a_odBoxOk 3
      ⟨2333, 2341, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_14 :
    m7a_09a_odBoxOk 3
      ⟨2341, 2349, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_15 :
    m7a_09a_odBoxOk 3
      ⟨2349, 2357, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_16 :
    m7a_09a_odBoxOk 3
      ⟨2357, 2365, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_17 :
    m7a_09a_odBoxOk 3
      ⟨2365, 2373, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_18 :
    m7a_09a_odBoxOk 3
      ⟨2373, 2381, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_19 :
    m7a_09a_odBoxOk 3
      ⟨2381, 2389, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_20 :
    m7a_09a_odBoxOk 3
      ⟨2389, 2397, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_21 :
    m7a_09a_odBoxOk 3
      ⟨2397, 2413, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_22 :
    m7a_09a_odBoxOk 3
      ⟨2413, 2429, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_23 :
    m7a_09a_odBoxOk 3
      ⟨2429, 2445, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_24 :
    m7a_09a_odBoxOk 3
      ⟨2445, 2461, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_25 :
    m7a_09a_odBoxOk 3
      ⟨2461, 2477, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_26 :
    m7a_09a_odBoxOk 3
      ⟨2477, 2493, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_27 :
    m7a_09a_odBoxOk 3
      ⟨2493, 2509, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_09a_od3_g0_28 :
    m7a_09a_odBoxOk 3
      ⟨2509, 2525, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_09a_od3_g0_boxes : List OddFastBox :=
  [⟨2149, 2165, 512, 44, 12, 1, true⟩, ⟨2165, 2181, 512, 44, 12, 1, true⟩,
   ⟨2181, 2197, 512, 44, 12, 1, true⟩, ⟨2197, 2213, 512, 44, 12, 1, true⟩,
   ⟨2213, 2229, 512, 44, 13, 1, true⟩, ⟨2229, 2245, 512, 44, 13, 1, true⟩,
   ⟨2245, 2261, 512, 44, 14, 1, true⟩, ⟨2261, 2277, 512, 44, 14, 1, true⟩,
   ⟨2277, 2293, 512, 44, 15, 1, true⟩, ⟨2293, 2309, 512, 44, 16, 1, true⟩,
   ⟨2309, 2317, 512, 44, 13, 1, false⟩, ⟨2317, 2325, 512, 44, 13, 1, false⟩,
   ⟨2325, 2333, 512, 44, 13, 1, false⟩, ⟨2333, 2341, 512, 44, 13, 1, false⟩,
   ⟨2341, 2349, 512, 44, 13, 1, false⟩, ⟨2349, 2357, 512, 44, 12, 1, false⟩,
   ⟨2357, 2365, 512, 44, 12, 1, false⟩, ⟨2365, 2373, 512, 44, 12, 1, false⟩,
   ⟨2373, 2381, 512, 44, 12, 1, false⟩, ⟨2381, 2389, 512, 44, 12, 1, false⟩,
   ⟨2389, 2397, 512, 44, 12, 1, false⟩, ⟨2397, 2413, 512, 44, 14, 1, false⟩,
   ⟨2413, 2429, 512, 44, 13, 1, false⟩, ⟨2429, 2445, 512, 44, 12, 1, false⟩,
   ⟨2445, 2461, 512, 44, 12, 1, false⟩, ⟨2461, 2477, 512, 44, 12, 1, false⟩,
   ⟨2477, 2493, 512, 44, 11, 1, false⟩, ⟨2493, 2509, 512, 44, 11, 1, false⟩,
   ⟨2509, 2525, 512, 44, 11, 1, false⟩]
private theorem m7a_09a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_09a_pPos m7a_09a_pNeg m7a_09a_pPosCol m7a_09a_pNegCol
      1024 1027 2490 2495 2000 3 48 1 2525 512 2149 512 m7a_09a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_09a_od3_g0_28 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_09a_od3_g0 :
    OnRect 1024 1027 2490 2495 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_09a_alpha 48 1 3
        2149 512 2525 512) :=
  m7a_09a_gOddSeg 3 2149 512 (by decide) 2525 512 (by decide)
    m7a_09a_od3_g0_boxes rfl m7a_09a_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
