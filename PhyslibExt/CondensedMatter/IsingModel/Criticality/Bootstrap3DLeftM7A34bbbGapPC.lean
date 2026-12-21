/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A34bbbCore

/-!
# Tile-level gap boxes for `m7a_34bbb` (windows the parent `pcp026` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_34bbb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_34bbb_m11 m7a_34bbb_m12 m7a_34bbb_m22
      m7a_34bbb_m11Col m7a_34bbb_m12Col m7a_34bbb_m22Col
      m7a_34bbb_hsI m7a_34bbb_hσI m7a_34bbb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 5135 5140 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_34bbb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_34bbb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_34bbb_m11 m7a_34bbb_m12 m7a_34bbb_m22
    m7a_34bbb_m11Col m7a_34bbb_m12Col m7a_34bbb_m22Col
    (by decide) (by decide) (by decide) m7a_34bbb_mat_ok
    m7a_34bbb_m11Col_ok m7a_34bbb_m12Col_ok m7a_34bbb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_34bbb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_34bbb_pPos m7a_34bbb_pNeg
      m7a_34bbb_pPosCol m7a_34bbb_pNegCol
      2057 2060 5135 5140 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 5135 5140 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_34bbb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_34bbb_δ0I.Mem s35_scale
      (((5135 + 5140 - (2057 + 2060) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_34bbb_hδI.Mem s35_scale
      (((5140 - 5135 + (2060 - 2057) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_34bbb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_34bbb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_34bbb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_34bbb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_34bbb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_34bbb_psi_ok
    m7a_34bbb_pPosCol_ok m7a_34bbb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_34bbb_od0_g0_0 :
    m7a_34bbb_odBoxOk 0
      ⟨384, 387, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od0_g0_1 :
    m7a_34bbb_odBoxOk 0
      ⟨387, 390, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private def m7a_34bbb_od0_g0_boxes : List OddFastBox :=
  [⟨384, 387, 128, 45, 13, 1, false⟩, ⟨387, 390, 128, 45, 10, 1, false⟩]
private theorem m7a_34bbb_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_34bbb_pPos m7a_34bbb_pNeg m7a_34bbb_pPosCol m7a_34bbb_pNegCol
      2057 2060 5135 5140 4000 0 48 1 390 128 384 128 m7a_34bbb_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_34bbb_od0_g0 :
    OnRect 2057 2060 5135 5140 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_34bbb_alpha 48 1 0
        384 128 390 128) :=
  m7a_34bbb_gOddSeg 0 384 128 (by decide) 390 128 (by decide)
    m7a_34bbb_od0_g0_boxes rfl m7a_34bbb_od0_g0_ok

private theorem m7a_34bbb_od1_g0_0 :
    m7a_34bbb_odBoxOk 1
      ⟨512, 517, 256, 46, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od1_g0_1 :
    m7a_34bbb_odBoxOk 1
      ⟨517, 527, 256, 46, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od1_g0_2 :
    m7a_34bbb_odBoxOk 1
      ⟨527, 532, 256, 46, 12, 1, true⟩ = true := by
  decide +kernel
private def m7a_34bbb_od1_g0_boxes : List OddFastBox :=
  [⟨512, 517, 256, 46, 14, 4, true⟩, ⟨517, 527, 256, 46, 14, 4, true⟩,
   ⟨527, 532, 256, 46, 12, 1, true⟩]
private theorem m7a_34bbb_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_34bbb_pPos m7a_34bbb_pNeg m7a_34bbb_pPosCol m7a_34bbb_pNegCol
      2057 2060 5135 5140 4000 1 48 1 532 256 512 256 m7a_34bbb_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od1_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_34bbb_od1_g0 :
    OnRect 2057 2060 5135 5140 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_34bbb_alpha 48 1 1
        512 256 532 256) :=
  m7a_34bbb_gOddSeg 1 512 256 (by decide) 532 256 (by decide)
    m7a_34bbb_od1_g0_boxes rfl m7a_34bbb_od1_g0_ok

private theorem m7a_34bbb_od2_g0_0 :
    m7a_34bbb_odBoxOk 2
      ⟨1665, 1681, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_1 :
    m7a_34bbb_odBoxOk 2
      ⟨1681, 1697, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_2 :
    m7a_34bbb_odBoxOk 2
      ⟨1697, 1713, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_3 :
    m7a_34bbb_odBoxOk 2
      ⟨1713, 1729, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_4 :
    m7a_34bbb_odBoxOk 2
      ⟨1729, 1737, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_5 :
    m7a_34bbb_odBoxOk 2
      ⟨1737, 1745, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_6 :
    m7a_34bbb_odBoxOk 2
      ⟨1745, 1753, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_7 :
    m7a_34bbb_odBoxOk 2
      ⟨1753, 1761, 512, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_8 :
    m7a_34bbb_odBoxOk 2
      ⟨1761, 1765, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_9 :
    m7a_34bbb_odBoxOk 2
      ⟨1765, 1769, 512, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_10 :
    m7a_34bbb_odBoxOk 2
      ⟨1769, 1773, 512, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_11 :
    m7a_34bbb_odBoxOk 2
      ⟨1773, 1777, 512, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_12 :
    m7a_34bbb_odBoxOk 2
      ⟨1777, 1781, 512, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_13 :
    m7a_34bbb_odBoxOk 2
      ⟨1781, 1785, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_14 :
    m7a_34bbb_odBoxOk 2
      ⟨1785, 1793, 512, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_15 :
    m7a_34bbb_odBoxOk 2
      ⟨1793, 1797, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_16 :
    m7a_34bbb_odBoxOk 2
      ⟨1797, 1801, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_17 :
    m7a_34bbb_odBoxOk 2
      ⟨1801, 1805, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_18 :
    m7a_34bbb_odBoxOk 2
      ⟨1805, 1809, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_19 :
    m7a_34bbb_odBoxOk 2
      ⟨1809, 1817, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_20 :
    m7a_34bbb_odBoxOk 2
      ⟨1817, 1825, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_21 :
    m7a_34bbb_odBoxOk 2
      ⟨1825, 1833, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_22 :
    m7a_34bbb_odBoxOk 2
      ⟨1833, 1841, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_23 :
    m7a_34bbb_odBoxOk 2
      ⟨1841, 1849, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_24 :
    m7a_34bbb_odBoxOk 2
      ⟨1849, 1857, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_25 :
    m7a_34bbb_odBoxOk 2
      ⟨1857, 1865, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_26 :
    m7a_34bbb_odBoxOk 2
      ⟨1865, 1873, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_27 :
    m7a_34bbb_odBoxOk 2
      ⟨1873, 1889, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_28 :
    m7a_34bbb_odBoxOk 2
      ⟨1889, 1905, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_29 :
    m7a_34bbb_odBoxOk 2
      ⟨1905, 1921, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_30 :
    m7a_34bbb_odBoxOk 2
      ⟨1921, 1937, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_31 :
    m7a_34bbb_odBoxOk 2
      ⟨1937, 1953, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_32 :
    m7a_34bbb_odBoxOk 2
      ⟨1953, 1969, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_33 :
    m7a_34bbb_odBoxOk 2
      ⟨1969, 1985, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_34 :
    m7a_34bbb_odBoxOk 2
      ⟨1985, 2001, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_35 :
    m7a_34bbb_odBoxOk 2
      ⟨2001, 2017, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_36 :
    m7a_34bbb_odBoxOk 2
      ⟨2017, 2033, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_37 :
    m7a_34bbb_odBoxOk 2
      ⟨2033, 2049, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_38 :
    m7a_34bbb_odBoxOk 2
      ⟨2049, 2065, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_39 :
    m7a_34bbb_odBoxOk 2
      ⟨2065, 2081, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_40 :
    m7a_34bbb_odBoxOk 2
      ⟨2081, 2097, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_41 :
    m7a_34bbb_odBoxOk 2
      ⟨2097, 2113, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_42 :
    m7a_34bbb_odBoxOk 2
      ⟨2113, 2129, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_43 :
    m7a_34bbb_odBoxOk 2
      ⟨2129, 2145, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_44 :
    m7a_34bbb_odBoxOk 2
      ⟨2145, 2161, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_45 :
    m7a_34bbb_odBoxOk 2
      ⟨2161, 2177, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_46 :
    m7a_34bbb_odBoxOk 2
      ⟨2177, 2193, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_47 :
    m7a_34bbb_odBoxOk 2
      ⟨2193, 2209, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_48 :
    m7a_34bbb_odBoxOk 2
      ⟨2209, 2225, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_49 :
    m7a_34bbb_odBoxOk 2
      ⟨2225, 2241, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_50 :
    m7a_34bbb_odBoxOk 2
      ⟨2241, 2257, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_51 :
    m7a_34bbb_odBoxOk 2
      ⟨2257, 2273, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_52 :
    m7a_34bbb_odBoxOk 2
      ⟨2273, 2289, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_53 :
    m7a_34bbb_odBoxOk 2
      ⟨2289, 2297, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_54 :
    m7a_34bbb_odBoxOk 2
      ⟨2297, 2305, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_55 :
    m7a_34bbb_odBoxOk 2
      ⟨2305, 2313, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_56 :
    m7a_34bbb_odBoxOk 2
      ⟨2313, 2321, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_57 :
    m7a_34bbb_odBoxOk 2
      ⟨2321, 2329, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_58 :
    m7a_34bbb_odBoxOk 2
      ⟨2329, 2337, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_59 :
    m7a_34bbb_odBoxOk 2
      ⟨2337, 2345, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_60 :
    m7a_34bbb_odBoxOk 2
      ⟨2345, 2353, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_61 :
    m7a_34bbb_odBoxOk 2
      ⟨2353, 2361, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_62 :
    m7a_34bbb_odBoxOk 2
      ⟨2361, 2369, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_63 :
    m7a_34bbb_odBoxOk 2
      ⟨2369, 2377, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_64 :
    m7a_34bbb_odBoxOk 2
      ⟨2377, 2385, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_65 :
    m7a_34bbb_odBoxOk 2
      ⟨2385, 2393, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_66 :
    m7a_34bbb_odBoxOk 2
      ⟨2393, 2401, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_67 :
    m7a_34bbb_odBoxOk 2
      ⟨2401, 2417, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_68 :
    m7a_34bbb_odBoxOk 2
      ⟨2417, 2433, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_69 :
    m7a_34bbb_odBoxOk 2
      ⟨2433, 2449, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_70 :
    m7a_34bbb_odBoxOk 2
      ⟨2449, 2465, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_71 :
    m7a_34bbb_odBoxOk 2
      ⟨2465, 2481, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_72 :
    m7a_34bbb_odBoxOk 2
      ⟨2481, 2497, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od2_g0_73 :
    m7a_34bbb_odBoxOk 2
      ⟨2497, 2521, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_34bbb_od2_g0_boxes : List OddFastBox :=
  [⟨1665, 1681, 512, 45, 12, 1, true⟩, ⟨1681, 1697, 512, 45, 13, 1, true⟩,
   ⟨1697, 1713, 512, 45, 13, 1, true⟩, ⟨1713, 1729, 512, 45, 15, 1, true⟩,
   ⟨1729, 1737, 512, 45, 13, 1, true⟩, ⟨1737, 1745, 512, 45, 14, 1, true⟩,
   ⟨1745, 1753, 512, 45, 15, 1, true⟩, ⟨1753, 1761, 512, 45, 16, 4, true⟩,
   ⟨1761, 1765, 512, 45, 15, 1, true⟩, ⟨1765, 1769, 512, 45, 17, 1, true⟩,
   ⟨1769, 1773, 512, 45, 17, 1, true⟩, ⟨1773, 1777, 512, 45, 17, 1, true⟩,
   ⟨1777, 1781, 512, 45, 16, 1, true⟩, ⟨1781, 1785, 512, 45, 15, 1, true⟩,
   ⟨1785, 1793, 512, 45, 15, 4, true⟩, ⟨1793, 1797, 512, 45, 14, 1, false⟩,
   ⟨1797, 1801, 512, 45, 14, 1, false⟩, ⟨1801, 1805, 512, 45, 13, 1, false⟩,
   ⟨1805, 1809, 512, 45, 13, 1, false⟩, ⟨1809, 1817, 512, 45, 15, 1, false⟩,
   ⟨1817, 1825, 512, 45, 14, 1, false⟩, ⟨1825, 1833, 512, 45, 13, 1, false⟩,
   ⟨1833, 1841, 512, 45, 13, 1, false⟩, ⟨1841, 1849, 512, 45, 13, 1, false⟩,
   ⟨1849, 1857, 512, 45, 12, 1, false⟩, ⟨1857, 1865, 512, 45, 12, 1, false⟩,
   ⟨1865, 1873, 512, 45, 12, 1, false⟩, ⟨1873, 1889, 512, 45, 14, 1, false⟩,
   ⟨1889, 1905, 512, 45, 13, 1, false⟩, ⟨1905, 1921, 512, 45, 12, 1, false⟩,
   ⟨1921, 1937, 512, 45, 12, 1, false⟩, ⟨1937, 1953, 512, 45, 12, 1, false⟩,
   ⟨1953, 1969, 512, 45, 11, 1, false⟩, ⟨1969, 1985, 512, 45, 11, 1, false⟩,
   ⟨1985, 2001, 512, 45, 11, 1, false⟩, ⟨2001, 2017, 512, 45, 11, 1, false⟩,
   ⟨2017, 2033, 512, 45, 11, 1, false⟩, ⟨2033, 2049, 512, 45, 11, 1, false⟩,
   ⟨2049, 2065, 512, 44, 11, 1, false⟩, ⟨2065, 2081, 512, 44, 11, 1, false⟩,
   ⟨2081, 2097, 512, 44, 11, 1, false⟩, ⟨2097, 2113, 512, 44, 11, 1, false⟩,
   ⟨2113, 2129, 512, 44, 11, 1, false⟩, ⟨2129, 2145, 512, 44, 11, 1, false⟩,
   ⟨2145, 2161, 512, 44, 11, 1, false⟩, ⟨2161, 2177, 512, 44, 11, 1, false⟩,
   ⟨2177, 2193, 512, 44, 11, 1, false⟩, ⟨2193, 2209, 512, 44, 12, 1, false⟩,
   ⟨2209, 2225, 512, 44, 12, 1, false⟩, ⟨2225, 2241, 512, 44, 12, 1, false⟩,
   ⟨2241, 2257, 512, 44, 13, 1, false⟩, ⟨2257, 2273, 512, 44, 13, 1, false⟩,
   ⟨2273, 2289, 512, 44, 14, 1, false⟩, ⟨2289, 2297, 512, 44, 12, 1, false⟩,
   ⟨2297, 2305, 512, 44, 12, 1, false⟩, ⟨2305, 2313, 512, 44, 13, 1, false⟩,
   ⟨2313, 2321, 512, 44, 13, 1, false⟩, ⟨2321, 2329, 512, 44, 13, 1, false⟩,
   ⟨2329, 2337, 512, 44, 13, 1, false⟩, ⟨2337, 2345, 512, 44, 13, 1, false⟩,
   ⟨2345, 2353, 512, 44, 13, 1, false⟩, ⟨2353, 2361, 512, 44, 13, 1, false⟩,
   ⟨2361, 2369, 512, 44, 13, 1, false⟩, ⟨2369, 2377, 512, 44, 13, 1, false⟩,
   ⟨2377, 2385, 512, 44, 13, 1, false⟩, ⟨2385, 2393, 512, 44, 12, 1, false⟩,
   ⟨2393, 2401, 512, 44, 12, 1, false⟩, ⟨2401, 2417, 512, 44, 14, 1, false⟩,
   ⟨2417, 2433, 512, 44, 13, 1, false⟩, ⟨2433, 2449, 512, 44, 12, 1, false⟩,
   ⟨2449, 2465, 512, 44, 11, 1, false⟩, ⟨2465, 2481, 512, 44, 11, 1, false⟩,
   ⟨2481, 2497, 512, 44, 11, 1, false⟩, ⟨2497, 2521, 512, 44, 11, 1, false⟩]
private theorem m7a_34bbb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_34bbb_pPos m7a_34bbb_pNeg m7a_34bbb_pPosCol m7a_34bbb_pNegCol
      2057 2060 5135 5140 4000 2 48 1 2521 512 1665 512 m7a_34bbb_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od2_g0_73 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_34bbb_od2_g0 :
    OnRect 2057 2060 5135 5140 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_34bbb_alpha 48 1 2
        1665 512 2521 512) :=
  m7a_34bbb_gOddSeg 2 1665 512 (by decide) 2521 512 (by decide)
    m7a_34bbb_od2_g0_boxes rfl m7a_34bbb_od2_g0_ok

private theorem m7a_34bbb_od3_g0_0 :
    m7a_34bbb_odBoxOk 3
      ⟨4221, 4253, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_1 :
    m7a_34bbb_odBoxOk 3
      ⟨4253, 4285, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_2 :
    m7a_34bbb_odBoxOk 3
      ⟨4285, 4317, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_3 :
    m7a_34bbb_odBoxOk 3
      ⟨4317, 4349, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_4 :
    m7a_34bbb_odBoxOk 3
      ⟨4349, 4381, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_5 :
    m7a_34bbb_odBoxOk 3
      ⟨4381, 4413, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_6 :
    m7a_34bbb_odBoxOk 3
      ⟨4413, 4445, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_7 :
    m7a_34bbb_odBoxOk 3
      ⟨4445, 4477, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_8 :
    m7a_34bbb_odBoxOk 3
      ⟨4477, 4509, 1024, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_9 :
    m7a_34bbb_odBoxOk 3
      ⟨4509, 4525, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_10 :
    m7a_34bbb_odBoxOk 3
      ⟨4525, 4541, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_11 :
    m7a_34bbb_odBoxOk 3
      ⟨4541, 4557, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_12 :
    m7a_34bbb_odBoxOk 3
      ⟨4557, 4573, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_13 :
    m7a_34bbb_odBoxOk 3
      ⟨4573, 4589, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_14 :
    m7a_34bbb_odBoxOk 3
      ⟨4589, 4605, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_15 :
    m7a_34bbb_odBoxOk 3
      ⟨4605, 4621, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_16 :
    m7a_34bbb_odBoxOk 3
      ⟨4621, 4629, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_17 :
    m7a_34bbb_odBoxOk 3
      ⟨4629, 4637, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_18 :
    m7a_34bbb_odBoxOk 3
      ⟨4637, 4645, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_19 :
    m7a_34bbb_odBoxOk 3
      ⟨4645, 4661, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_20 :
    m7a_34bbb_odBoxOk 3
      ⟨4661, 4677, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_21 :
    m7a_34bbb_odBoxOk 3
      ⟨4677, 4693, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_22 :
    m7a_34bbb_odBoxOk 3
      ⟨4693, 4709, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_23 :
    m7a_34bbb_odBoxOk 3
      ⟨4709, 4725, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_24 :
    m7a_34bbb_odBoxOk 3
      ⟨4725, 4741, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_25 :
    m7a_34bbb_odBoxOk 3
      ⟨4741, 4757, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_26 :
    m7a_34bbb_odBoxOk 3
      ⟨4757, 4773, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_27 :
    m7a_34bbb_odBoxOk 3
      ⟨4773, 4789, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_28 :
    m7a_34bbb_odBoxOk 3
      ⟨4789, 4805, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_29 :
    m7a_34bbb_odBoxOk 3
      ⟨4805, 4821, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_30 :
    m7a_34bbb_odBoxOk 3
      ⟨4821, 4853, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_31 :
    m7a_34bbb_odBoxOk 3
      ⟨4853, 4885, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_32 :
    m7a_34bbb_odBoxOk 3
      ⟨4885, 4917, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_33 :
    m7a_34bbb_odBoxOk 3
      ⟨4917, 4949, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_34 :
    m7a_34bbb_odBoxOk 3
      ⟨4949, 4981, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_35 :
    m7a_34bbb_odBoxOk 3
      ⟨4981, 5013, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_36 :
    m7a_34bbb_odBoxOk 3
      ⟨5013, 5041, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od3_g0_37 :
    m7a_34bbb_odBoxOk 3
      ⟨5041, 5069, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m7a_34bbb_od3_g0_boxes : List OddFastBox :=
  [⟨4221, 4253, 1024, 44, 12, 1, true⟩, ⟨4253, 4285, 1024, 44, 12, 1, true⟩,
   ⟨4285, 4317, 1024, 44, 12, 1, true⟩, ⟨4317, 4349, 1024, 44, 12, 1, true⟩,
   ⟨4349, 4381, 1024, 44, 13, 1, true⟩, ⟨4381, 4413, 1024, 44, 13, 1, true⟩,
   ⟨4413, 4445, 1024, 44, 14, 1, true⟩, ⟨4445, 4477, 1024, 44, 14, 1, true⟩,
   ⟨4477, 4509, 1024, 44, 15, 4, true⟩, ⟨4509, 4525, 1024, 44, 13, 1, true⟩,
   ⟨4525, 4541, 1024, 44, 13, 1, true⟩, ⟨4541, 4557, 1024, 44, 14, 1, true⟩,
   ⟨4557, 4573, 1024, 44, 14, 1, true⟩, ⟨4573, 4589, 1024, 44, 14, 1, true⟩,
   ⟨4589, 4605, 1024, 44, 14, 1, true⟩, ⟨4605, 4621, 1024, 44, 14, 1, true⟩,
   ⟨4621, 4629, 1024, 44, 13, 1, false⟩, ⟨4629, 4637, 1024, 44, 13, 1, false⟩,
   ⟨4637, 4645, 1024, 44, 13, 1, false⟩, ⟨4645, 4661, 1024, 44, 16, 1, false⟩,
   ⟨4661, 4677, 1024, 44, 14, 1, false⟩, ⟨4677, 4693, 1024, 44, 14, 1, false⟩,
   ⟨4693, 4709, 1024, 44, 14, 1, false⟩, ⟨4709, 4725, 1024, 44, 13, 1, false⟩,
   ⟨4725, 4741, 1024, 44, 13, 1, false⟩, ⟨4741, 4757, 1024, 44, 12, 1, false⟩,
   ⟨4757, 4773, 1024, 44, 12, 1, false⟩, ⟨4773, 4789, 1024, 44, 12, 1, false⟩,
   ⟨4789, 4805, 1024, 44, 12, 1, false⟩, ⟨4805, 4821, 1024, 44, 12, 1, false⟩,
   ⟨4821, 4853, 1024, 44, 14, 1, false⟩, ⟨4853, 4885, 1024, 44, 13, 1, false⟩,
   ⟨4885, 4917, 1024, 44, 12, 1, false⟩, ⟨4917, 4949, 1024, 44, 12, 1, false⟩,
   ⟨4949, 4981, 1024, 44, 11, 1, false⟩, ⟨4981, 5013, 1024, 44, 11, 1, false⟩,
   ⟨5013, 5041, 1024, 44, 11, 1, false⟩, ⟨5041, 5069, 1024, 44, 10, 1, false⟩]
private theorem m7a_34bbb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_34bbb_pPos m7a_34bbb_pNeg m7a_34bbb_pPosCol m7a_34bbb_pNegCol
      2057 2060 5135 5140 4000 3 48 1 5069 1024 4221 1024 m7a_34bbb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od3_g0_37 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_34bbb_od3_g0 :
    OnRect 2057 2060 5135 5140 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_34bbb_alpha 48 1 3
        4221 1024 5069 1024) :=
  m7a_34bbb_gOddSeg 3 4221 1024 (by decide) 5069 1024 (by decide)
    m7a_34bbb_od3_g0_boxes rfl m7a_34bbb_od3_g0_ok

private theorem m7a_34bbb_od4_g0_0 :
    m7a_34bbb_odBoxOk 4
      ⟨2994, 3011, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od4_g0_1 :
    m7a_34bbb_odBoxOk 4
      ⟨3011, 3028, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od4_g0_2 :
    m7a_34bbb_odBoxOk 4
      ⟨3028, 3045, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od4_g0_3 :
    m7a_34bbb_odBoxOk 4
      ⟨6090, 6107, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od4_g0_4 :
    m7a_34bbb_odBoxOk 4
      ⟨6107, 6124, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od4_g0_5 :
    m7a_34bbb_odBoxOk 4
      ⟨6124, 6141, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od4_g0_6 :
    m7a_34bbb_odBoxOk 4
      ⟨6141, 6158, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od4_g0_7 :
    m7a_34bbb_odBoxOk 4
      ⟨3079, 3096, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od4_g0_8 :
    m7a_34bbb_odBoxOk 4
      ⟨3096, 3113, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od4_g0_9 :
    m7a_34bbb_odBoxOk 4
      ⟨3113, 3130, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_34bbb_od4_g0_boxes : List OddFastBox :=
  [⟨2994, 3011, 512, 43, 11, 1, false⟩, ⟨3011, 3028, 512, 43, 13, 1, false⟩,
   ⟨3028, 3045, 512, 43, 15, 1, false⟩, ⟨6090, 6107, 1024, 43, 11, 1, false⟩,
   ⟨6107, 6124, 1024, 43, 11, 1, false⟩, ⟨6124, 6141, 1024, 43, 11, 1, false⟩,
   ⟨6141, 6158, 1024, 43, 11, 1, false⟩, ⟨3079, 3096, 512, 42, 13, 1, false⟩,
   ⟨3096, 3113, 512, 42, 12, 1, false⟩, ⟨3113, 3130, 512, 42, 11, 1, false⟩]
private theorem m7a_34bbb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_34bbb_pPos m7a_34bbb_pNeg m7a_34bbb_pPosCol m7a_34bbb_pNegCol
      2057 2060 5135 5140 4000 4 48 1 3130 512 2994 512 m7a_34bbb_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od4_g0_9 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_34bbb_od4_g0 :
    OnRect 2057 2060 5135 5140 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_34bbb_alpha 48 1 4
        2994 512 3130 512) :=
  m7a_34bbb_gOddSeg 4 2994 512 (by decide) 3130 512 (by decide)
    m7a_34bbb_od4_g0_boxes rfl m7a_34bbb_od4_g0_ok

private theorem m7a_34bbb_od6_g0_0 :
    m7a_34bbb_odBoxOk 6
      ⟨7541, 7569, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od6_g0_1 :
    m7a_34bbb_odBoxOk 6
      ⟨7569, 7597, 1024, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od6_g0_2 :
    m7a_34bbb_odBoxOk 6
      ⟨7597, 7625, 1024, 41, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od6_g0_3 :
    m7a_34bbb_odBoxOk 6
      ⟨7625, 7639, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od6_g0_4 :
    m7a_34bbb_odBoxOk 6
      ⟨7639, 7653, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od6_g0_5 :
    m7a_34bbb_odBoxOk 6
      ⟨7653, 7667, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od6_g0_6 :
    m7a_34bbb_odBoxOk 6
      ⟨7667, 7695, 1024, 41, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od6_g0_7 :
    m7a_34bbb_odBoxOk 6
      ⟨7695, 7709, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od6_g0_8 :
    m7a_34bbb_odBoxOk 6
      ⟨7709, 7737, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34bbb_od6_g0_9 :
    m7a_34bbb_odBoxOk 6
      ⟨7737, 7765, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m7a_34bbb_od6_g0_boxes : List OddFastBox :=
  [⟨7541, 7569, 1024, 41, 12, 1, true⟩, ⟨7569, 7597, 1024, 41, 13, 1, true⟩,
   ⟨7597, 7625, 1024, 41, 14, 1, true⟩, ⟨7625, 7639, 1024, 41, 11, 1, true⟩,
   ⟨7639, 7653, 1024, 41, 11, 1, true⟩, ⟨7653, 7667, 1024, 41, 11, 1, true⟩,
   ⟨7667, 7695, 1024, 41, 15, 1, true⟩, ⟨7695, 7709, 1024, 41, 11, 1, false⟩,
   ⟨7709, 7737, 1024, 41, 15, 1, false⟩, ⟨7737, 7765, 1024, 41, 12, 1, false⟩]
private theorem m7a_34bbb_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_34bbb_pPos m7a_34bbb_pNeg m7a_34bbb_pPosCol m7a_34bbb_pNegCol
      2057 2060 5135 5140 4000 6 48 1 7765 1024 7541 1024 m7a_34bbb_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_34bbb_od6_g0_9 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_34bbb_od6_g0 :
    OnRect 2057 2060 5135 5140 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_34bbb_alpha 48 1 6
        7541 1024 7765 1024) :=
  m7a_34bbb_gOddSeg 6 7541 1024 (by decide) 7765 1024 (by decide)
    m7a_34bbb_od6_g0_boxes rfl m7a_34bbb_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
