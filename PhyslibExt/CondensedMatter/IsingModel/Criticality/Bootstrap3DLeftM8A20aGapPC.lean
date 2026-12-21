/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A20aCore

/-!
# Tile-level gap boxes for `m8a_20a` (windows the parent `pcp056` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m8a_20a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m8a_20a_m11 m8a_20a_m12 m8a_20a_m22
      m8a_20a_m11Col m8a_20a_m12Col m8a_20a_m22Col
      m8a_20a_hsI m8a_20a_hσI m8a_20a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2440 2445 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_20a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8a_20a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m8a_20a_m11 m8a_20a_m12 m8a_20a_m22
    m8a_20a_m11Col m8a_20a_m12Col m8a_20a_m22Col
    (by decide) (by decide) (by decide) m8a_20a_mat_ok
    m8a_20a_m11Col_ok m8a_20a_m12Col_ok m8a_20a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m8a_20a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m8a_20a_pPos m8a_20a_pNeg
      m8a_20a_pPosCol m8a_20a_pNegCol
      1032 1034 2440 2445 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2440 2445 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_20a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m8a_20a_δ0I.Mem s35_scale
      (((2440 + 2445 - (1032 + 1034) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m8a_20a_hδI.Mem s35_scale
      (((2445 - 2440 + (1034 - 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8a_20a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8a_20a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m8a_20a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m8a_20a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8a_20a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m8a_20a_psi_ok
    m8a_20a_pPosCol_ok m8a_20a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m8a_20a_od0_g0_0 :
    m8a_20a_odBoxOk 0
      ⟨96, 97, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private def m8a_20a_od0_g0_boxes : List OddFastBox :=
  [⟨96, 97, 32, 45, 10, 1, false⟩]
private theorem m8a_20a_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_20a_pPos m8a_20a_pNeg m8a_20a_pPosCol m8a_20a_pNegCol
      1032 1034 2440 2445 2000 0 48 1 97 32 96 32 m8a_20a_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_20a_od0_g0 :
    OnRect 1032 1034 2440 2445 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_20a_alpha 48 1 0
        96 32 97 32) :=
  m8a_20a_gOddSeg 0 96 32 (by decide) 97 32 (by decide)
    m8a_20a_od0_g0_boxes rfl m8a_20a_od0_g0_ok

private theorem m8a_20a_od1_g0_0 :
    m8a_20a_odBoxOk 1
      ⟨256, 261, 128, 46, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od1_g0_1 :
    m8a_20a_odBoxOk 1
      ⟨261, 266, 128, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od1_g0_2 :
    m8a_20a_odBoxOk 1
      ⟨266, 271, 128, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od1_g0_3 :
    m8a_20a_odBoxOk 1
      ⟨271, 276, 128, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od1_g0_4 :
    m8a_20a_odBoxOk 1
      ⟨276, 281, 128, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od1_g0_5 :
    m8a_20a_odBoxOk 1
      ⟨281, 286, 128, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od1_g0_6 :
    m8a_20a_odBoxOk 1
      ⟨286, 291, 128, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od1_g0_7 :
    m8a_20a_odBoxOk 1
      ⟨291, 296, 128, 46, 11, 1, true⟩ = true := by
  decide +kernel
private def m8a_20a_od1_g0_boxes : List OddFastBox :=
  [⟨256, 261, 128, 46, 12, 4, true⟩, ⟨261, 266, 128, 46, 14, 1, true⟩,
   ⟨266, 271, 128, 46, 13, 1, true⟩, ⟨271, 276, 128, 46, 13, 1, true⟩,
   ⟨276, 281, 128, 46, 12, 1, true⟩, ⟨281, 286, 128, 46, 12, 1, true⟩,
   ⟨286, 291, 128, 46, 11, 1, true⟩, ⟨291, 296, 128, 46, 11, 1, true⟩]
private theorem m8a_20a_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_20a_pPos m8a_20a_pNeg m8a_20a_pPosCol m8a_20a_pNegCol
      1032 1034 2440 2445 2000 1 48 1 296 128 256 128 m8a_20a_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od1_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od1_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od1_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od1_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od1_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_20a_od1_g0 :
    OnRect 1032 1034 2440 2445 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_20a_alpha 48 1 1
        256 128 296 128) :=
  m8a_20a_gOddSeg 1 256 128 (by decide) 296 128 (by decide)
    m8a_20a_od1_g0_boxes rfl m8a_20a_od1_g0_ok

private theorem m8a_20a_od2_g0_0 :
    m8a_20a_odBoxOk 2
      ⟨1627, 1643, 512, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_1 :
    m8a_20a_odBoxOk 2
      ⟨1643, 1659, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_2 :
    m8a_20a_odBoxOk 2
      ⟨1659, 1675, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_3 :
    m8a_20a_odBoxOk 2
      ⟨1675, 1691, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_4 :
    m8a_20a_odBoxOk 2
      ⟨1691, 1699, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_5 :
    m8a_20a_odBoxOk 2
      ⟨1699, 1707, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_6 :
    m8a_20a_odBoxOk 2
      ⟨1707, 1715, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_7 :
    m8a_20a_odBoxOk 2
      ⟨1715, 1719, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_8 :
    m8a_20a_odBoxOk 2
      ⟨1719, 1723, 512, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_9 :
    m8a_20a_odBoxOk 2
      ⟨1723, 1727, 512, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_10 :
    m8a_20a_odBoxOk 2
      ⟨1727, 1729, 512, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_11 :
    m8a_20a_odBoxOk 2
      ⟨1729, 1731, 512, 51, 19, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_12 :
    m8a_20a_odBoxOk 2
      ⟨1731, 1733, 512, 51, 19, 5, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_13 :
    m8a_20a_odBoxOk 2
      ⟨1733, 1735, 512, 51, 17, 5, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_14 :
    m8a_20a_odBoxOk 2
      ⟨1735, 1737, 512, 51, 21, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_15 :
    m8a_20a_odBoxOk 2
      ⟨1737, 1741, 512, 45, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_16 :
    m8a_20a_odBoxOk 2
      ⟨1741, 1745, 512, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_17 :
    m8a_20a_odBoxOk 2
      ⟨1745, 1753, 512, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_18 :
    m8a_20a_odBoxOk 2
      ⟨1753, 1761, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_19 :
    m8a_20a_odBoxOk 2
      ⟨1761, 1769, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_20 :
    m8a_20a_odBoxOk 2
      ⟨1769, 1785, 512, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_21 :
    m8a_20a_odBoxOk 2
      ⟨1785, 1801, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_22 :
    m8a_20a_odBoxOk 2
      ⟨1801, 1809, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_23 :
    m8a_20a_odBoxOk 2
      ⟨1809, 1817, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_24 :
    m8a_20a_odBoxOk 2
      ⟨1817, 1833, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_25 :
    m8a_20a_odBoxOk 2
      ⟨1833, 1849, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_26 :
    m8a_20a_odBoxOk 2
      ⟨1849, 1865, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_27 :
    m8a_20a_odBoxOk 2
      ⟨1865, 1881, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_28 :
    m8a_20a_odBoxOk 2
      ⟨1881, 1897, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_29 :
    m8a_20a_odBoxOk 2
      ⟨1897, 1913, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_30 :
    m8a_20a_odBoxOk 2
      ⟨1913, 1929, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_31 :
    m8a_20a_odBoxOk 2
      ⟨1929, 1945, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_32 :
    m8a_20a_odBoxOk 2
      ⟨1945, 1961, 512, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_33 :
    m8a_20a_odBoxOk 2
      ⟨1961, 1993, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_34 :
    m8a_20a_odBoxOk 2
      ⟨1993, 2025, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_35 :
    m8a_20a_odBoxOk 2
      ⟨2025, 2057, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_36 :
    m8a_20a_odBoxOk 2
      ⟨2057, 2089, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_37 :
    m8a_20a_odBoxOk 2
      ⟨2089, 2121, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_38 :
    m8a_20a_odBoxOk 2
      ⟨2121, 2153, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_39 :
    m8a_20a_odBoxOk 2
      ⟨2153, 2185, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_40 :
    m8a_20a_odBoxOk 2
      ⟨2185, 2217, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_41 :
    m8a_20a_odBoxOk 2
      ⟨2217, 2249, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_42 :
    m8a_20a_odBoxOk 2
      ⟨2249, 2281, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_43 :
    m8a_20a_odBoxOk 2
      ⟨2281, 2313, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_44 :
    m8a_20a_odBoxOk 2
      ⟨2313, 2345, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_45 :
    m8a_20a_odBoxOk 2
      ⟨2345, 2377, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_46 :
    m8a_20a_odBoxOk 2
      ⟨2377, 2409, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_47 :
    m8a_20a_odBoxOk 2
      ⟨2409, 2441, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_48 :
    m8a_20a_odBoxOk 2
      ⟨2441, 2473, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_49 :
    m8a_20a_odBoxOk 2
      ⟨2473, 2505, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_50 :
    m8a_20a_odBoxOk 2
      ⟨2505, 2534, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od2_g0_51 :
    m8a_20a_odBoxOk 2
      ⟨2534, 2563, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m8a_20a_od2_g0_boxes : List OddFastBox :=
  [⟨1627, 1643, 512, 45, 11, 1, true⟩, ⟨1643, 1659, 512, 45, 12, 1, true⟩,
   ⟨1659, 1675, 512, 45, 13, 1, true⟩, ⟨1675, 1691, 512, 45, 14, 1, true⟩,
   ⟨1691, 1699, 512, 45, 13, 1, true⟩, ⟨1699, 1707, 512, 45, 14, 1, true⟩,
   ⟨1707, 1715, 512, 45, 15, 1, true⟩, ⟨1715, 1719, 512, 45, 15, 1, true⟩,
   ⟨1719, 1723, 512, 45, 15, 4, true⟩, ⟨1723, 1727, 512, 45, 16, 4, true⟩,
   ⟨1727, 1729, 512, 51, 16, 4, true⟩, ⟨1729, 1731, 512, 51, 19, 4, true⟩,
   ⟨1731, 1733, 512, 51, 19, 5, true⟩, ⟨1733, 1735, 512, 51, 17, 5, true⟩,
   ⟨1735, 1737, 512, 51, 21, 4, true⟩, ⟨1737, 1741, 512, 45, 16, 5, true⟩,
   ⟨1741, 1745, 512, 45, 15, 4, true⟩, ⟨1745, 1753, 512, 45, 16, 4, true⟩,
   ⟨1753, 1761, 512, 45, 15, 1, true⟩, ⟨1761, 1769, 512, 45, 14, 1, true⟩,
   ⟨1769, 1785, 512, 45, 14, 4, true⟩, ⟨1785, 1801, 512, 45, 13, 1, true⟩,
   ⟨1801, 1809, 512, 45, 12, 1, false⟩, ⟨1809, 1817, 512, 45, 12, 1, false⟩,
   ⟨1817, 1833, 512, 45, 14, 1, false⟩, ⟨1833, 1849, 512, 45, 12, 1, false⟩,
   ⟨1849, 1865, 512, 45, 12, 1, false⟩, ⟨1865, 1881, 512, 45, 11, 1, false⟩,
   ⟨1881, 1897, 512, 45, 11, 1, false⟩, ⟨1897, 1913, 512, 45, 11, 1, false⟩,
   ⟨1913, 1929, 512, 45, 11, 1, false⟩, ⟨1929, 1945, 512, 45, 11, 1, false⟩,
   ⟨1945, 1961, 512, 45, 10, 1, false⟩, ⟨1961, 1993, 512, 45, 13, 1, false⟩,
   ⟨1993, 2025, 512, 45, 12, 1, false⟩, ⟨2025, 2057, 512, 45, 11, 1, false⟩,
   ⟨2057, 2089, 512, 44, 11, 1, false⟩, ⟨2089, 2121, 512, 44, 11, 1, false⟩,
   ⟨2121, 2153, 512, 44, 11, 1, false⟩, ⟨2153, 2185, 512, 44, 11, 1, false⟩,
   ⟨2185, 2217, 512, 44, 11, 1, false⟩, ⟨2217, 2249, 512, 44, 11, 1, false⟩,
   ⟨2249, 2281, 512, 44, 11, 1, false⟩, ⟨2281, 2313, 512, 44, 11, 1, false⟩,
   ⟨2313, 2345, 512, 44, 12, 1, false⟩, ⟨2345, 2377, 512, 44, 12, 1, false⟩,
   ⟨2377, 2409, 512, 44, 12, 1, false⟩, ⟨2409, 2441, 512, 44, 12, 1, false⟩,
   ⟨2441, 2473, 512, 44, 12, 1, false⟩, ⟨2473, 2505, 512, 44, 11, 1, false⟩,
   ⟨2505, 2534, 512, 44, 11, 1, false⟩, ⟨2534, 2563, 512, 44, 11, 1, false⟩]
private theorem m8a_20a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_20a_pPos m8a_20a_pNeg m8a_20a_pPosCol m8a_20a_pNegCol
      1032 1034 2440 2445 2000 2 48 1 2563 512 1627 512 m8a_20a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od2_g0_51 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_20a_od2_g0 :
    OnRect 1032 1034 2440 2445 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_20a_alpha 48 1 2
        1627 512 2563 512) :=
  m8a_20a_gOddSeg 2 1627 512 (by decide) 2563 512 (by decide)
    m8a_20a_od2_g0_boxes rfl m8a_20a_od2_g0_ok

private theorem m8a_20a_od3_g0_0 :
    m8a_20a_odBoxOk 3
      ⟨256, 257, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private def m8a_20a_od3_g0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 11, 1, true⟩]
private theorem m8a_20a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_20a_pPos m8a_20a_pNeg m8a_20a_pPosCol m8a_20a_pNegCol
      1032 1034 2440 2445 2000 3 48 1 257 64 256 64 m8a_20a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_20a_od3_g0 :
    OnRect 1032 1034 2440 2445 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_20a_alpha 48 1 3
        256 64 257 64) :=
  m8a_20a_gOddSeg 3 256 64 (by decide) 257 64 (by decide)
    m8a_20a_od3_g0_boxes rfl m8a_20a_od3_g0_ok

private theorem m8a_20a_od3_g1_0 :
    m8a_20a_odBoxOk 3
      ⟨4257, 4321, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_1 :
    m8a_20a_odBoxOk 3
      ⟨4321, 4385, 1024, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_2 :
    m8a_20a_odBoxOk 3
      ⟨4385, 4417, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_3 :
    m8a_20a_odBoxOk 3
      ⟨4417, 4449, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_4 :
    m8a_20a_odBoxOk 3
      ⟨4449, 4481, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_5 :
    m8a_20a_odBoxOk 3
      ⟨4481, 4513, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_6 :
    m8a_20a_odBoxOk 3
      ⟨4513, 4545, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_7 :
    m8a_20a_odBoxOk 3
      ⟨4545, 4577, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_8 :
    m8a_20a_odBoxOk 3
      ⟨4577, 4609, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_9 :
    m8a_20a_odBoxOk 3
      ⟨4609, 4625, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_10 :
    m8a_20a_odBoxOk 3
      ⟨4625, 4641, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_11 :
    m8a_20a_odBoxOk 3
      ⟨4641, 4657, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_12 :
    m8a_20a_odBoxOk 3
      ⟨4657, 4673, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_13 :
    m8a_20a_odBoxOk 3
      ⟨4673, 4689, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_14 :
    m8a_20a_odBoxOk 3
      ⟨4689, 4705, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_15 :
    m8a_20a_odBoxOk 3
      ⟨4705, 4721, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_16 :
    m8a_20a_odBoxOk 3
      ⟨4721, 4737, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_17 :
    m8a_20a_odBoxOk 3
      ⟨4737, 4753, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_18 :
    m8a_20a_odBoxOk 3
      ⟨4753, 4769, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_19 :
    m8a_20a_odBoxOk 3
      ⟨4769, 4801, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_20 :
    m8a_20a_odBoxOk 3
      ⟨4801, 4833, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_21 :
    m8a_20a_odBoxOk 3
      ⟨4833, 4865, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_22 :
    m8a_20a_odBoxOk 3
      ⟨4865, 4897, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_23 :
    m8a_20a_odBoxOk 3
      ⟨4897, 4929, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_24 :
    m8a_20a_odBoxOk 3
      ⟨4929, 4961, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_25 :
    m8a_20a_odBoxOk 3
      ⟨4961, 4993, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_26 :
    m8a_20a_odBoxOk 3
      ⟨4993, 5025, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od3_g1_27 :
    m8a_20a_odBoxOk 3
      ⟨5025, 5057, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m8a_20a_od3_g1_boxes : List OddFastBox :=
  [⟨4257, 4321, 1024, 44, 14, 1, true⟩, ⟨4321, 4385, 1024, 44, 13, 4, true⟩,
   ⟨4385, 4417, 1024, 44, 11, 1, true⟩, ⟨4417, 4449, 1024, 44, 12, 1, true⟩,
   ⟨4449, 4481, 1024, 44, 12, 1, true⟩, ⟨4481, 4513, 1024, 44, 12, 1, true⟩,
   ⟨4513, 4545, 1024, 44, 12, 1, true⟩, ⟨4545, 4577, 1024, 44, 12, 1, true⟩,
   ⟨4577, 4609, 1024, 44, 13, 1, true⟩, ⟨4609, 4625, 1024, 44, 12, 1, false⟩,
   ⟨4625, 4641, 1024, 44, 12, 1, false⟩, ⟨4641, 4657, 1024, 44, 12, 1, false⟩,
   ⟨4657, 4673, 1024, 44, 12, 1, false⟩, ⟨4673, 4689, 1024, 44, 12, 1, false⟩,
   ⟨4689, 4705, 1024, 44, 12, 1, false⟩, ⟨4705, 4721, 1024, 44, 12, 1, false⟩,
   ⟨4721, 4737, 1024, 44, 12, 1, false⟩, ⟨4737, 4753, 1024, 44, 12, 1, false⟩,
   ⟨4753, 4769, 1024, 44, 12, 1, false⟩, ⟨4769, 4801, 1024, 44, 14, 1, false⟩,
   ⟨4801, 4833, 1024, 44, 13, 1, false⟩, ⟨4833, 4865, 1024, 44, 12, 1, false⟩,
   ⟨4865, 4897, 1024, 44, 12, 1, false⟩, ⟨4897, 4929, 1024, 44, 11, 1, false⟩,
   ⟨4929, 4961, 1024, 44, 11, 1, false⟩, ⟨4961, 4993, 1024, 44, 11, 1, false⟩,
   ⟨4993, 5025, 1024, 44, 10, 1, false⟩, ⟨5025, 5057, 1024, 44, 10, 1, false⟩]
private theorem m8a_20a_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_20a_pPos m8a_20a_pNeg m8a_20a_pPosCol m8a_20a_pNegCol
      1032 1034 2440 2445 2000 3 48 1 5057 1024 4257 1024 m8a_20a_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od3_g1_27 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_20a_od3_g1 :
    OnRect 1032 1034 2440 2445 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_20a_alpha 48 1 3
        4257 1024 5057 1024) :=
  m8a_20a_gOddSeg 3 4257 1024 (by decide) 5057 1024 (by decide)
    m8a_20a_od3_g1_boxes rfl m8a_20a_od3_g1_ok

private theorem m8a_20a_od4_g0_0 :
    m8a_20a_odBoxOk 4
      ⟨2929, 2955, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od4_g0_1 :
    m8a_20a_odBoxOk 4
      ⟨2955, 2981, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od4_g0_2 :
    m8a_20a_odBoxOk 4
      ⟨2981, 3007, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od4_g0_3 :
    m8a_20a_odBoxOk 4
      ⟨3007, 3033, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def m8a_20a_od4_g0_boxes : List OddFastBox :=
  [⟨2929, 2955, 512, 43, 11, 1, false⟩, ⟨2955, 2981, 512, 43, 11, 1, false⟩,
   ⟨2981, 3007, 512, 43, 11, 1, false⟩, ⟨3007, 3033, 512, 43, 11, 1, false⟩]
private theorem m8a_20a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_20a_pPos m8a_20a_pNeg m8a_20a_pPosCol m8a_20a_pNegCol
      1032 1034 2440 2445 2000 4 48 1 3033 512 2929 512 m8a_20a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od4_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_20a_od4_g0 :
    OnRect 1032 1034 2440 2445 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_20a_alpha 48 1 4
        2929 512 3033 512) :=
  m8a_20a_gOddSeg 4 2929 512 (by decide) 3033 512 (by decide)
    m8a_20a_od4_g0_boxes rfl m8a_20a_od4_g0_ok

private theorem m8a_20a_od5_g0_0 :
    m8a_20a_odBoxOk 5
      ⟨6497, 6531, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od5_g0_1 :
    m8a_20a_odBoxOk 5
      ⟨6531, 6565, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od5_g0_2 :
    m8a_20a_odBoxOk 5
      ⟨6565, 6582, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od5_g0_3 :
    m8a_20a_odBoxOk 5
      ⟨6582, 6599, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od5_g0_4 :
    m8a_20a_odBoxOk 5
      ⟨6599, 6616, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od5_g0_5 :
    m8a_20a_odBoxOk 5
      ⟨6616, 6633, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od5_g0_6 :
    m8a_20a_odBoxOk 5
      ⟨6633, 6650, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od5_g0_7 :
    m8a_20a_odBoxOk 5
      ⟨6650, 6667, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od5_g0_8 :
    m8a_20a_odBoxOk 5
      ⟨6667, 6684, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od5_g0_9 :
    m8a_20a_odBoxOk 5
      ⟨6684, 6701, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od5_g0_10 :
    m8a_20a_odBoxOk 5
      ⟨6701, 6735, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_20a_od5_g0_11 :
    m8a_20a_odBoxOk 5
      ⟨6735, 6769, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m8a_20a_od5_g0_boxes : List OddFastBox :=
  [⟨6497, 6531, 1024, 42, 12, 1, true⟩, ⟨6531, 6565, 1024, 42, 13, 1, true⟩,
   ⟨6565, 6582, 1024, 42, 11, 1, true⟩, ⟨6582, 6599, 1024, 42, 12, 1, true⟩,
   ⟨6599, 6616, 1024, 42, 12, 1, true⟩, ⟨6616, 6633, 1024, 42, 12, 1, true⟩,
   ⟨6633, 6650, 1024, 42, 11, 1, true⟩, ⟨6650, 6667, 1024, 42, 11, 1, true⟩,
   ⟨6667, 6684, 1024, 42, 11, 1, false⟩, ⟨6684, 6701, 1024, 42, 11, 1, false⟩,
   ⟨6701, 6735, 1024, 42, 12, 1, false⟩, ⟨6735, 6769, 1024, 42, 11, 1, false⟩]
private theorem m8a_20a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_20a_pPos m8a_20a_pNeg m8a_20a_pPosCol m8a_20a_pNegCol
      1032 1034 2440 2445 2000 5 48 1 6769 1024 6497 1024 m8a_20a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od5_g0_11 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_20a_od5_g0 :
    OnRect 1032 1034 2440 2445 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_20a_alpha 48 1 5
        6497 1024 6769 1024) :=
  m8a_20a_gOddSeg 5 6497 1024 (by decide) 6769 1024 (by decide)
    m8a_20a_od5_g0_boxes rfl m8a_20a_od5_g0_ok

private theorem m8a_20a_od6_g0_0 :
    m8a_20a_odBoxOk 6
      ⟨3699, 3714, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od6_g0_1 :
    m8a_20a_odBoxOk 6
      ⟨3714, 3729, 512, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od6_g0_2 :
    m8a_20a_odBoxOk 6
      ⟨3729, 3744, 512, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od6_g0_3 :
    m8a_20a_odBoxOk 6
      ⟨3744, 3759, 512, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od6_g0_4 :
    m8a_20a_odBoxOk 6
      ⟨3759, 3774, 512, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od6_g0_5 :
    m8a_20a_odBoxOk 6
      ⟨3774, 3789, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od6_g0_6 :
    m8a_20a_odBoxOk 6
      ⟨3789, 3804, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_20a_od6_g0_7 :
    m8a_20a_odBoxOk 6
      ⟨3804, 3819, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private def m8a_20a_od6_g0_boxes : List OddFastBox :=
  [⟨3699, 3714, 512, 41, 11, 1, true⟩, ⟨3714, 3729, 512, 41, 12, 1, true⟩,
   ⟨3729, 3744, 512, 41, 12, 1, true⟩, ⟨3744, 3759, 512, 41, 12, 1, true⟩,
   ⟨3759, 3774, 512, 41, 12, 1, true⟩, ⟨3774, 3789, 512, 41, 11, 1, true⟩,
   ⟨3789, 3804, 512, 41, 11, 1, true⟩, ⟨3804, 3819, 512, 41, 11, 1, true⟩]
private theorem m8a_20a_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_20a_pPos m8a_20a_pNeg m8a_20a_pPosCol m8a_20a_pNegCol
      1032 1034 2440 2445 2000 6 48 1 3819 512 3699 512 m8a_20a_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_20a_od6_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_20a_od6_g0 :
    OnRect 1032 1034 2440 2445 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_20a_alpha 48 1 6
        3699 512 3819 512) :=
  m8a_20a_gOddSeg 6 3699 512 (by decide) 3819 512 (by decide)
    m8a_20a_od6_g0_boxes rfl m8a_20a_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
