/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A31abaCore

/-!
# Tile-level gap boxes for `m7a_31aba` (windows the parent `pcp040` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_31aba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_31aba_m11 m7a_31aba_m12 m7a_31aba_m22
      m7a_31aba_m11Col m7a_31aba_m12Col m7a_31aba_m22Col
      m7a_31aba_hsI m7a_31aba_hσI m7a_31aba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 5060 5065 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_31aba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_31aba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_31aba_m11 m7a_31aba_m12 m7a_31aba_m22
    m7a_31aba_m11Col m7a_31aba_m12Col m7a_31aba_m22Col
    (by decide) (by decide) (by decide) m7a_31aba_mat_ok
    m7a_31aba_m11Col_ok m7a_31aba_m12Col_ok m7a_31aba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_31aba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_31aba_pPos m7a_31aba_pNeg
      m7a_31aba_pPosCol m7a_31aba_pNegCol
      2057 2060 5060 5065 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 5060 5065 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_31aba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_31aba_δ0I.Mem s35_scale
      (((5060 + 5065 - (2057 + 2060) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_31aba_hδI.Mem s35_scale
      (((5065 - 5060 + (2060 - 2057) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_31aba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_31aba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_31aba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_31aba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_31aba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_31aba_psi_ok
    m7a_31aba_pPosCol_ok m7a_31aba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_31aba_od0_g0_0 :
    m7a_31aba_odBoxOk 0
      ⟨96, 97, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_31aba_od0_g0_boxes : List OddFastBox :=
  [⟨96, 97, 32, 45, 11, 1, false⟩]
private theorem m7a_31aba_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_31aba_pPos m7a_31aba_pNeg m7a_31aba_pPosCol m7a_31aba_pNegCol
      2057 2060 5060 5065 4000 0 48 1 97 32 96 32 m7a_31aba_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_31aba_od0_g0 :
    OnRect 2057 2060 5060 5065 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_31aba_alpha 48 1 0
        96 32 97 32) :=
  m7a_31aba_gOddSeg 0 96 32 (by decide) 97 32 (by decide)
    m7a_31aba_od0_g0_boxes rfl m7a_31aba_od0_g0_ok

private theorem m7a_31aba_od1_g0_0 :
    m7a_31aba_odBoxOk 1
      ⟨256, 261, 128, 46, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od1_g0_1 :
    m7a_31aba_odBoxOk 1
      ⟨261, 266, 128, 46, 14, 1, true⟩ = true := by
  decide +kernel
private def m7a_31aba_od1_g0_boxes : List OddFastBox :=
  [⟨256, 261, 128, 46, 15, 4, true⟩, ⟨261, 266, 128, 46, 14, 1, true⟩]
private theorem m7a_31aba_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_31aba_pPos m7a_31aba_pNeg m7a_31aba_pPosCol m7a_31aba_pNegCol
      2057 2060 5060 5065 4000 1 48 1 266 128 256 128 m7a_31aba_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od1_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_31aba_od1_g0 :
    OnRect 2057 2060 5060 5065 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_31aba_alpha 48 1 1
        256 128 266 128) :=
  m7a_31aba_gOddSeg 1 256 128 (by decide) 266 128 (by decide)
    m7a_31aba_od1_g0_boxes rfl m7a_31aba_od1_g0_ok

private theorem m7a_31aba_od2_g0_0 :
    m7a_31aba_odBoxOk 2
      ⟨1665, 1681, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_1 :
    m7a_31aba_odBoxOk 2
      ⟨1681, 1697, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_2 :
    m7a_31aba_odBoxOk 2
      ⟨1697, 1713, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_3 :
    m7a_31aba_odBoxOk 2
      ⟨1713, 1729, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_4 :
    m7a_31aba_odBoxOk 2
      ⟨1729, 1737, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_5 :
    m7a_31aba_odBoxOk 2
      ⟨1737, 1745, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_6 :
    m7a_31aba_odBoxOk 2
      ⟨1745, 1753, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_7 :
    m7a_31aba_odBoxOk 2
      ⟨1753, 1757, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_8 :
    m7a_31aba_odBoxOk 2
      ⟨1757, 1761, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_9 :
    m7a_31aba_odBoxOk 2
      ⟨1761, 1765, 512, 45, 19, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_10 :
    m7a_31aba_odBoxOk 2
      ⟨1765, 1769, 512, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_11 :
    m7a_31aba_odBoxOk 2
      ⟨1769, 1771, 512, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_12 :
    m7a_31aba_odBoxOk 2
      ⟨1771, 1773, 512, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_13 :
    m7a_31aba_odBoxOk 2
      ⟨1773, 1775, 512, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_14 :
    m7a_31aba_odBoxOk 2
      ⟨1775, 1779, 512, 45, 19, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_15 :
    m7a_31aba_odBoxOk 2
      ⟨1779, 1783, 512, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_16 :
    m7a_31aba_odBoxOk 2
      ⟨1783, 1787, 512, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_17 :
    m7a_31aba_odBoxOk 2
      ⟨1787, 1795, 512, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_18 :
    m7a_31aba_odBoxOk 2
      ⟨1795, 1799, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_19 :
    m7a_31aba_odBoxOk 2
      ⟨1799, 1803, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_20 :
    m7a_31aba_odBoxOk 2
      ⟨1803, 1807, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_21 :
    m7a_31aba_odBoxOk 2
      ⟨1807, 1811, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_22 :
    m7a_31aba_odBoxOk 2
      ⟨1811, 1819, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_23 :
    m7a_31aba_odBoxOk 2
      ⟨1819, 1827, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_24 :
    m7a_31aba_odBoxOk 2
      ⟨1827, 1835, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_25 :
    m7a_31aba_odBoxOk 2
      ⟨1835, 1843, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_26 :
    m7a_31aba_odBoxOk 2
      ⟨1843, 1851, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_27 :
    m7a_31aba_odBoxOk 2
      ⟨1851, 1859, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_28 :
    m7a_31aba_odBoxOk 2
      ⟨1859, 1867, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_29 :
    m7a_31aba_odBoxOk 2
      ⟨1867, 1875, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_30 :
    m7a_31aba_odBoxOk 2
      ⟨1875, 1891, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_31 :
    m7a_31aba_odBoxOk 2
      ⟨1891, 1907, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_32 :
    m7a_31aba_odBoxOk 2
      ⟨1907, 1923, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_33 :
    m7a_31aba_odBoxOk 2
      ⟨1923, 1939, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_34 :
    m7a_31aba_odBoxOk 2
      ⟨1939, 1955, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_35 :
    m7a_31aba_odBoxOk 2
      ⟨1955, 1971, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_36 :
    m7a_31aba_odBoxOk 2
      ⟨1971, 1987, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_37 :
    m7a_31aba_odBoxOk 2
      ⟨1987, 2003, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_38 :
    m7a_31aba_odBoxOk 2
      ⟨2003, 2019, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_39 :
    m7a_31aba_odBoxOk 2
      ⟨2019, 2035, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_40 :
    m7a_31aba_odBoxOk 2
      ⟨2035, 2051, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_41 :
    m7a_31aba_odBoxOk 2
      ⟨2051, 2067, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_42 :
    m7a_31aba_odBoxOk 2
      ⟨2067, 2083, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_43 :
    m7a_31aba_odBoxOk 2
      ⟨2083, 2099, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_44 :
    m7a_31aba_odBoxOk 2
      ⟨2099, 2115, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_45 :
    m7a_31aba_odBoxOk 2
      ⟨2115, 2131, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_46 :
    m7a_31aba_odBoxOk 2
      ⟨2131, 2147, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_47 :
    m7a_31aba_odBoxOk 2
      ⟨2147, 2163, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_48 :
    m7a_31aba_odBoxOk 2
      ⟨2163, 2179, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_49 :
    m7a_31aba_odBoxOk 2
      ⟨2179, 2195, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_50 :
    m7a_31aba_odBoxOk 2
      ⟨2195, 2211, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_51 :
    m7a_31aba_odBoxOk 2
      ⟨2211, 2227, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_52 :
    m7a_31aba_odBoxOk 2
      ⟨2227, 2243, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_53 :
    m7a_31aba_odBoxOk 2
      ⟨2243, 2259, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_54 :
    m7a_31aba_odBoxOk 2
      ⟨2259, 2275, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_55 :
    m7a_31aba_odBoxOk 2
      ⟨2275, 2291, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_56 :
    m7a_31aba_odBoxOk 2
      ⟨2291, 2307, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_57 :
    m7a_31aba_odBoxOk 2
      ⟨2307, 2323, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_58 :
    m7a_31aba_odBoxOk 2
      ⟨2323, 2339, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_59 :
    m7a_31aba_odBoxOk 2
      ⟨2339, 2355, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_60 :
    m7a_31aba_odBoxOk 2
      ⟨2355, 2371, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_61 :
    m7a_31aba_odBoxOk 2
      ⟨2371, 2387, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_62 :
    m7a_31aba_odBoxOk 2
      ⟨2387, 2403, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_63 :
    m7a_31aba_odBoxOk 2
      ⟨2403, 2419, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_64 :
    m7a_31aba_odBoxOk 2
      ⟨2419, 2435, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_65 :
    m7a_31aba_odBoxOk 2
      ⟨2435, 2451, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_66 :
    m7a_31aba_odBoxOk 2
      ⟨2451, 2467, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od2_g0_67 :
    m7a_31aba_odBoxOk 2
      ⟨2467, 2489, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_31aba_od2_g0_boxes : List OddFastBox :=
  [⟨1665, 1681, 512, 45, 12, 1, true⟩, ⟨1681, 1697, 512, 45, 13, 1, true⟩,
   ⟨1697, 1713, 512, 45, 13, 1, true⟩, ⟨1713, 1729, 512, 45, 15, 1, true⟩,
   ⟨1729, 1737, 512, 45, 13, 1, true⟩, ⟨1737, 1745, 512, 45, 14, 1, true⟩,
   ⟨1745, 1753, 512, 45, 15, 1, true⟩, ⟨1753, 1757, 512, 45, 15, 1, true⟩,
   ⟨1757, 1761, 512, 45, 15, 1, true⟩, ⟨1761, 1765, 512, 45, 19, 1, true⟩,
   ⟨1765, 1769, 512, 45, 17, 4, true⟩, ⟨1769, 1771, 512, 51, 16, 4, true⟩,
   ⟨1771, 1773, 512, 51, 16, 4, true⟩, ⟨1773, 1775, 512, 51, 16, 4, true⟩,
   ⟨1775, 1779, 512, 45, 19, 4, true⟩, ⟨1779, 1783, 512, 45, 15, 4, true⟩,
   ⟨1783, 1787, 512, 45, 16, 1, true⟩, ⟨1787, 1795, 512, 45, 16, 4, true⟩,
   ⟨1795, 1799, 512, 45, 14, 1, false⟩, ⟨1799, 1803, 512, 45, 14, 1, false⟩,
   ⟨1803, 1807, 512, 45, 13, 1, false⟩, ⟨1807, 1811, 512, 45, 13, 1, false⟩,
   ⟨1811, 1819, 512, 45, 15, 1, false⟩, ⟨1819, 1827, 512, 45, 13, 1, false⟩,
   ⟨1827, 1835, 512, 45, 13, 1, false⟩, ⟨1835, 1843, 512, 45, 13, 1, false⟩,
   ⟨1843, 1851, 512, 45, 12, 1, false⟩, ⟨1851, 1859, 512, 45, 12, 1, false⟩,
   ⟨1859, 1867, 512, 45, 12, 1, false⟩, ⟨1867, 1875, 512, 45, 12, 1, false⟩,
   ⟨1875, 1891, 512, 45, 14, 1, false⟩, ⟨1891, 1907, 512, 45, 13, 1, false⟩,
   ⟨1907, 1923, 512, 45, 12, 1, false⟩, ⟨1923, 1939, 512, 45, 12, 1, false⟩,
   ⟨1939, 1955, 512, 45, 12, 1, false⟩, ⟨1955, 1971, 512, 45, 11, 1, false⟩,
   ⟨1971, 1987, 512, 45, 11, 1, false⟩, ⟨1987, 2003, 512, 45, 11, 1, false⟩,
   ⟨2003, 2019, 512, 45, 11, 1, false⟩, ⟨2019, 2035, 512, 45, 11, 1, false⟩,
   ⟨2035, 2051, 512, 45, 11, 1, false⟩, ⟨2051, 2067, 512, 44, 11, 1, false⟩,
   ⟨2067, 2083, 512, 44, 11, 1, false⟩, ⟨2083, 2099, 512, 44, 11, 1, false⟩,
   ⟨2099, 2115, 512, 44, 11, 1, false⟩, ⟨2115, 2131, 512, 44, 11, 1, false⟩,
   ⟨2131, 2147, 512, 44, 11, 1, false⟩, ⟨2147, 2163, 512, 44, 11, 1, false⟩,
   ⟨2163, 2179, 512, 44, 11, 1, false⟩, ⟨2179, 2195, 512, 44, 11, 1, false⟩,
   ⟨2195, 2211, 512, 44, 11, 1, false⟩, ⟨2211, 2227, 512, 44, 12, 1, false⟩,
   ⟨2227, 2243, 512, 44, 12, 1, false⟩, ⟨2243, 2259, 512, 44, 12, 1, false⟩,
   ⟨2259, 2275, 512, 44, 12, 1, false⟩, ⟨2275, 2291, 512, 44, 12, 1, false⟩,
   ⟨2291, 2307, 512, 44, 12, 1, false⟩, ⟨2307, 2323, 512, 44, 12, 1, false⟩,
   ⟨2323, 2339, 512, 44, 12, 1, false⟩, ⟨2339, 2355, 512, 44, 12, 1, false⟩,
   ⟨2355, 2371, 512, 44, 12, 1, false⟩, ⟨2371, 2387, 512, 44, 12, 1, false⟩,
   ⟨2387, 2403, 512, 44, 11, 1, false⟩, ⟨2403, 2419, 512, 44, 11, 1, false⟩,
   ⟨2419, 2435, 512, 44, 11, 1, false⟩, ⟨2435, 2451, 512, 44, 11, 1, false⟩,
   ⟨2451, 2467, 512, 44, 11, 1, false⟩, ⟨2467, 2489, 512, 44, 11, 1, false⟩]
private theorem m7a_31aba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_31aba_pPos m7a_31aba_pNeg m7a_31aba_pPosCol m7a_31aba_pNegCol
      2057 2060 5060 5065 4000 2 48 1 2489 512 1665 512 m7a_31aba_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od2_g0_67 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_31aba_od2_g0 :
    OnRect 2057 2060 5060 5065 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_31aba_alpha 48 1 2
        1665 512 2489 512) :=
  m7a_31aba_gOddSeg 2 1665 512 (by decide) 2489 512 (by decide)
    m7a_31aba_od2_g0_boxes rfl m7a_31aba_od2_g0_ok

private theorem m7a_31aba_od3_g0_0 :
    m7a_31aba_odBoxOk 3
      ⟨1063, 1071, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_1 :
    m7a_31aba_odBoxOk 3
      ⟨1071, 1079, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_2 :
    m7a_31aba_odBoxOk 3
      ⟨1079, 1087, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_3 :
    m7a_31aba_odBoxOk 3
      ⟨1087, 1095, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_4 :
    m7a_31aba_odBoxOk 3
      ⟨1095, 1103, 256, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_5 :
    m7a_31aba_odBoxOk 3
      ⟨1103, 1111, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_6 :
    m7a_31aba_odBoxOk 3
      ⟨1111, 1119, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_7 :
    m7a_31aba_odBoxOk 3
      ⟨1119, 1127, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_8 :
    m7a_31aba_odBoxOk 3
      ⟨1127, 1135, 256, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_9 :
    m7a_31aba_odBoxOk 3
      ⟨1135, 1139, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_10 :
    m7a_31aba_odBoxOk 3
      ⟨1139, 1143, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_11 :
    m7a_31aba_odBoxOk 3
      ⟨1143, 1147, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_12 :
    m7a_31aba_odBoxOk 3
      ⟨1147, 1151, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_13 :
    m7a_31aba_odBoxOk 3
      ⟨1151, 1155, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_14 :
    m7a_31aba_odBoxOk 3
      ⟨1155, 1159, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_15 :
    m7a_31aba_odBoxOk 3
      ⟨1159, 1163, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_16 :
    m7a_31aba_odBoxOk 3
      ⟨1163, 1167, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_17 :
    m7a_31aba_odBoxOk 3
      ⟨1167, 1171, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_18 :
    m7a_31aba_odBoxOk 3
      ⟨1171, 1175, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_19 :
    m7a_31aba_odBoxOk 3
      ⟨1175, 1179, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_20 :
    m7a_31aba_odBoxOk 3
      ⟨1179, 1183, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_21 :
    m7a_31aba_odBoxOk 3
      ⟨1183, 1187, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_22 :
    m7a_31aba_odBoxOk 3
      ⟨1187, 1191, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_23 :
    m7a_31aba_odBoxOk 3
      ⟨1191, 1195, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_24 :
    m7a_31aba_odBoxOk 3
      ⟨1195, 1199, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_25 :
    m7a_31aba_odBoxOk 3
      ⟨1199, 1203, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_26 :
    m7a_31aba_odBoxOk 3
      ⟨1203, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_27 :
    m7a_31aba_odBoxOk 3
      ⟨1211, 1219, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_28 :
    m7a_31aba_odBoxOk 3
      ⟨1219, 1227, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_29 :
    m7a_31aba_odBoxOk 3
      ⟨1227, 1235, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_30 :
    m7a_31aba_odBoxOk 3
      ⟨1235, 1243, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_31 :
    m7a_31aba_odBoxOk 3
      ⟨1243, 1251, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_32 :
    m7a_31aba_odBoxOk 3
      ⟨1251, 1259, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od3_g0_33 :
    m7a_31aba_odBoxOk 3
      ⟨1259, 1267, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_31aba_od3_g0_boxes : List OddFastBox :=
  [⟨1063, 1071, 256, 44, 12, 1, true⟩, ⟨1071, 1079, 256, 44, 12, 1, true⟩,
   ⟨1079, 1087, 256, 44, 12, 1, true⟩, ⟨1087, 1095, 256, 44, 12, 1, true⟩,
   ⟨1095, 1103, 256, 44, 12, 1, true⟩, ⟨1103, 1111, 256, 44, 13, 1, true⟩,
   ⟨1111, 1119, 256, 44, 14, 1, true⟩, ⟨1119, 1127, 256, 44, 14, 1, true⟩,
   ⟨1127, 1135, 256, 44, 16, 1, true⟩, ⟨1135, 1139, 256, 44, 13, 1, true⟩,
   ⟨1139, 1143, 256, 44, 13, 1, true⟩, ⟨1143, 1147, 256, 44, 13, 1, true⟩,
   ⟨1147, 1151, 256, 44, 13, 1, true⟩, ⟨1151, 1155, 256, 44, 13, 1, true⟩,
   ⟨1155, 1159, 256, 44, 14, 1, false⟩, ⟨1159, 1163, 256, 44, 14, 1, false⟩,
   ⟨1163, 1167, 256, 44, 14, 1, false⟩, ⟨1167, 1171, 256, 44, 13, 1, false⟩,
   ⟨1171, 1175, 256, 44, 13, 1, false⟩, ⟨1175, 1179, 256, 44, 13, 1, false⟩,
   ⟨1179, 1183, 256, 44, 12, 1, false⟩, ⟨1183, 1187, 256, 44, 12, 1, false⟩,
   ⟨1187, 1191, 256, 44, 12, 1, false⟩, ⟨1191, 1195, 256, 44, 12, 1, false⟩,
   ⟨1195, 1199, 256, 44, 12, 1, false⟩, ⟨1199, 1203, 256, 44, 12, 1, false⟩,
   ⟨1203, 1211, 256, 44, 14, 1, false⟩, ⟨1211, 1219, 256, 44, 13, 1, false⟩,
   ⟨1219, 1227, 256, 44, 12, 1, false⟩, ⟨1227, 1235, 256, 44, 12, 1, false⟩,
   ⟨1235, 1243, 256, 44, 11, 1, false⟩, ⟨1243, 1251, 256, 44, 11, 1, false⟩,
   ⟨1251, 1259, 256, 44, 11, 1, false⟩, ⟨1259, 1267, 256, 44, 11, 1, false⟩]
private theorem m7a_31aba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_31aba_pPos m7a_31aba_pNeg m7a_31aba_pPosCol m7a_31aba_pNegCol
      2057 2060 5060 5065 4000 3 48 1 1267 256 1063 256 m7a_31aba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od3_g0_33 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_31aba_od3_g0 :
    OnRect 2057 2060 5060 5065 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_31aba_alpha 48 1 3
        1063 256 1267 256) :=
  m7a_31aba_gOddSeg 3 1063 256 (by decide) 1267 256 (by decide)
    m7a_31aba_od3_g0_boxes rfl m7a_31aba_od3_g0_ok

private theorem m7a_31aba_od4_g0_0 :
    m7a_31aba_odBoxOk 4
      ⟨6051, 6079, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od4_g0_1 :
    m7a_31aba_odBoxOk 4
      ⟨6079, 6107, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od4_g0_2 :
    m7a_31aba_odBoxOk 4
      ⟨6107, 6135, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od4_g0_3 :
    m7a_31aba_odBoxOk 4
      ⟨6135, 6163, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m7a_31aba_od4_g0_boxes : List OddFastBox :=
  [⟨6051, 6079, 1024, 43, 10, 1, false⟩, ⟨6079, 6107, 1024, 43, 10, 1, false⟩,
   ⟨6107, 6135, 1024, 43, 10, 1, false⟩, ⟨6135, 6163, 1024, 43, 10, 1, false⟩]
private theorem m7a_31aba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_31aba_pPos m7a_31aba_pNeg m7a_31aba_pPosCol m7a_31aba_pNegCol
      2057 2060 5060 5065 4000 4 48 1 6163 1024 6051 1024 m7a_31aba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od4_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_31aba_od4_g0 :
    OnRect 2057 2060 5060 5065 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_31aba_alpha 48 1 4
        6051 1024 6163 1024) :=
  m7a_31aba_gOddSeg 4 6051 1024 (by decide) 6163 1024 (by decide)
    m7a_31aba_od4_g0_boxes rfl m7a_31aba_od4_g0_ok

private theorem m7a_31aba_od6_g0_0 :
    m7a_31aba_odBoxOk 6
      ⟨7553, 7593, 1024, 41, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od6_g0_1 :
    m7a_31aba_odBoxOk 6
      ⟨7593, 7613, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od6_g0_2 :
    m7a_31aba_odBoxOk 6
      ⟨7613, 7633, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od6_g0_3 :
    m7a_31aba_odBoxOk 6
      ⟨7633, 7653, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od6_g0_4 :
    m7a_31aba_odBoxOk 6
      ⟨7653, 7693, 1024, 41, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_31aba_od6_g0_5 :
    m7a_31aba_odBoxOk 6
      ⟨7693, 7713, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_31aba_od6_g0_boxes : List OddFastBox :=
  [⟨7553, 7593, 1024, 41, 14, 4, true⟩, ⟨7593, 7613, 1024, 41, 11, 1, true⟩,
   ⟨7613, 7633, 1024, 41, 11, 1, true⟩, ⟨7633, 7653, 1024, 41, 11, 1, true⟩,
   ⟨7653, 7693, 1024, 41, 15, 1, true⟩, ⟨7693, 7713, 1024, 41, 11, 1, false⟩]
private theorem m7a_31aba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_31aba_pPos m7a_31aba_pNeg m7a_31aba_pPosCol m7a_31aba_pNegCol
      2057 2060 5060 5065 4000 6 48 1 7713 1024 7553 1024 m7a_31aba_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_31aba_od6_g0_5 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_31aba_od6_g0 :
    OnRect 2057 2060 5060 5065 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_31aba_alpha 48 1 6
        7553 1024 7713 1024) :=
  m7a_31aba_gOddSeg 6 7553 1024 (by decide) 7713 1024 (by decide)
    m7a_31aba_od6_g0_boxes rfl m7a_31aba_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
