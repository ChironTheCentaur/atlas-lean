/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B29aCore

/-!
# Tile-level gap boxes for `m5b_29a` (windows the parent `pcp078` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m5b_29a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m5b_29a_m11 m5b_29a_m12 m5b_29a_m22
      m5b_29a_m11Col m5b_29a_m12Col m5b_29a_m22Col
      m5b_29a_hsI m5b_29a_hσI m5b_29a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1021 1024 2590 2595 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_29a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_29a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m5b_29a_m11 m5b_29a_m12 m5b_29a_m22
    m5b_29a_m11Col m5b_29a_m12Col m5b_29a_m22Col
    (by decide) (by decide) (by decide) m5b_29a_mat_ok
    m5b_29a_m11Col_ok m5b_29a_m12Col_ok m5b_29a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m5b_29a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m5b_29a_pPos m5b_29a_pNeg
      m5b_29a_pPosCol m5b_29a_pNegCol
      1021 1024 2590 2595 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1021 1024 2590 2595 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_29a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m5b_29a_δ0I.Mem s35_scale
      (((2590 + 2595 - (1021 + 1024) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m5b_29a_hδI.Mem s35_scale
      (((2595 - 2590 + (1024 - 1021) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_29a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_29a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m5b_29a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m5b_29a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_29a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m5b_29a_psi_ok
    m5b_29a_pPosCol_ok m5b_29a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m5b_29a_od2_g0_0 :
    m5b_29a_odBoxOk 2
      ⟨1715, 1747, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_1 :
    m5b_29a_odBoxOk 2
      ⟨1747, 1779, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_2 :
    m5b_29a_odBoxOk 2
      ⟨1779, 1811, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_3 :
    m5b_29a_odBoxOk 2
      ⟨1811, 1827, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_4 :
    m5b_29a_odBoxOk 2
      ⟨1827, 1843, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_5 :
    m5b_29a_odBoxOk 2
      ⟨1843, 1859, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_6 :
    m5b_29a_odBoxOk 2
      ⟨1859, 1875, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_7 :
    m5b_29a_odBoxOk 2
      ⟨1875, 1891, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_8 :
    m5b_29a_odBoxOk 2
      ⟨1891, 1907, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_9 :
    m5b_29a_odBoxOk 2
      ⟨1907, 1923, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_10 :
    m5b_29a_odBoxOk 2
      ⟨1923, 1939, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_11 :
    m5b_29a_odBoxOk 2
      ⟨1939, 1955, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_12 :
    m5b_29a_odBoxOk 2
      ⟨1955, 1971, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_13 :
    m5b_29a_odBoxOk 2
      ⟨1971, 1987, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_14 :
    m5b_29a_odBoxOk 2
      ⟨1987, 2003, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_15 :
    m5b_29a_odBoxOk 2
      ⟨2003, 2019, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_16 :
    m5b_29a_odBoxOk 2
      ⟨2019, 2035, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_17 :
    m5b_29a_odBoxOk 2
      ⟨2035, 2051, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_18 :
    m5b_29a_odBoxOk 2
      ⟨2051, 2067, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_19 :
    m5b_29a_odBoxOk 2
      ⟨2067, 2083, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_20 :
    m5b_29a_odBoxOk 2
      ⟨2083, 2099, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_21 :
    m5b_29a_odBoxOk 2
      ⟨2099, 2115, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_22 :
    m5b_29a_odBoxOk 2
      ⟨2115, 2131, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_23 :
    m5b_29a_odBoxOk 2
      ⟨2131, 2147, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_24 :
    m5b_29a_odBoxOk 2
      ⟨2147, 2163, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_25 :
    m5b_29a_odBoxOk 2
      ⟨2163, 2179, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_26 :
    m5b_29a_odBoxOk 2
      ⟨2179, 2195, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_27 :
    m5b_29a_odBoxOk 2
      ⟨2195, 2211, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_28 :
    m5b_29a_odBoxOk 2
      ⟨2211, 2219, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_29 :
    m5b_29a_odBoxOk 2
      ⟨2219, 2227, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_30 :
    m5b_29a_odBoxOk 2
      ⟨2227, 2235, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_31 :
    m5b_29a_odBoxOk 2
      ⟨2235, 2243, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_32 :
    m5b_29a_odBoxOk 2
      ⟨2243, 2251, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_33 :
    m5b_29a_odBoxOk 2
      ⟨2251, 2259, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_34 :
    m5b_29a_odBoxOk 2
      ⟨2259, 2267, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_35 :
    m5b_29a_odBoxOk 2
      ⟨2267, 2275, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_36 :
    m5b_29a_odBoxOk 2
      ⟨2275, 2283, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_37 :
    m5b_29a_odBoxOk 2
      ⟨2283, 2291, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_38 :
    m5b_29a_odBoxOk 2
      ⟨2291, 2299, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_39 :
    m5b_29a_odBoxOk 2
      ⟨2299, 2307, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_40 :
    m5b_29a_odBoxOk 2
      ⟨2307, 2315, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_41 :
    m5b_29a_odBoxOk 2
      ⟨2315, 2323, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_42 :
    m5b_29a_odBoxOk 2
      ⟨2323, 2339, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_43 :
    m5b_29a_odBoxOk 2
      ⟨2339, 2355, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_44 :
    m5b_29a_odBoxOk 2
      ⟨2355, 2371, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_45 :
    m5b_29a_odBoxOk 2
      ⟨2371, 2387, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_46 :
    m5b_29a_odBoxOk 2
      ⟨2387, 2403, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_47 :
    m5b_29a_odBoxOk 2
      ⟨2403, 2419, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_48 :
    m5b_29a_odBoxOk 2
      ⟨2419, 2435, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_49 :
    m5b_29a_odBoxOk 2
      ⟨2435, 2451, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_50 :
    m5b_29a_odBoxOk 2
      ⟨2451, 2467, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_51 :
    m5b_29a_odBoxOk 2
      ⟨2467, 2499, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od2_g0_52 :
    m5b_29a_odBoxOk 2
      ⟨2499, 2507, 512, 44, 9, 1, false⟩ = true := by
  decide +kernel
private def m5b_29a_od2_g0_boxes : List OddFastBox :=
  [⟨1715, 1747, 512, 45, 12, 1, true⟩, ⟨1747, 1779, 512, 45, 13, 1, true⟩,
   ⟨1779, 1811, 512, 45, 13, 1, true⟩, ⟨1811, 1827, 512, 45, 11, 1, false⟩,
   ⟨1827, 1843, 512, 45, 11, 1, false⟩, ⟨1843, 1859, 512, 45, 11, 1, false⟩,
   ⟨1859, 1875, 512, 45, 11, 1, false⟩, ⟨1875, 1891, 512, 45, 11, 1, false⟩,
   ⟨1891, 1907, 512, 45, 11, 1, false⟩, ⟨1907, 1923, 512, 45, 11, 1, false⟩,
   ⟨1923, 1939, 512, 45, 11, 1, false⟩, ⟨1939, 1955, 512, 45, 11, 1, false⟩,
   ⟨1955, 1971, 512, 45, 11, 1, false⟩, ⟨1971, 1987, 512, 45, 11, 1, false⟩,
   ⟨1987, 2003, 512, 45, 11, 1, false⟩, ⟨2003, 2019, 512, 45, 11, 1, false⟩,
   ⟨2019, 2035, 512, 45, 11, 1, false⟩, ⟨2035, 2051, 512, 45, 11, 1, false⟩,
   ⟨2051, 2067, 512, 44, 11, 1, false⟩, ⟨2067, 2083, 512, 44, 11, 1, false⟩,
   ⟨2083, 2099, 512, 44, 11, 1, false⟩, ⟨2099, 2115, 512, 44, 12, 1, false⟩,
   ⟨2115, 2131, 512, 44, 12, 1, false⟩, ⟨2131, 2147, 512, 44, 12, 1, false⟩,
   ⟨2147, 2163, 512, 44, 12, 1, false⟩, ⟨2163, 2179, 512, 44, 13, 1, false⟩,
   ⟨2179, 2195, 512, 44, 13, 1, false⟩, ⟨2195, 2211, 512, 44, 14, 1, false⟩,
   ⟨2211, 2219, 512, 44, 12, 1, false⟩, ⟨2219, 2227, 512, 44, 12, 1, false⟩,
   ⟨2227, 2235, 512, 44, 12, 1, false⟩, ⟨2235, 2243, 512, 44, 12, 1, false⟩,
   ⟨2243, 2251, 512, 44, 12, 1, false⟩, ⟨2251, 2259, 512, 44, 12, 1, false⟩,
   ⟨2259, 2267, 512, 44, 12, 1, false⟩, ⟨2267, 2275, 512, 44, 12, 1, false⟩,
   ⟨2275, 2283, 512, 44, 12, 1, false⟩, ⟨2283, 2291, 512, 44, 12, 1, false⟩,
   ⟨2291, 2299, 512, 44, 12, 1, false⟩, ⟨2299, 2307, 512, 44, 12, 1, false⟩,
   ⟨2307, 2315, 512, 44, 12, 1, false⟩, ⟨2315, 2323, 512, 44, 12, 1, false⟩,
   ⟨2323, 2339, 512, 44, 14, 1, false⟩, ⟨2339, 2355, 512, 44, 13, 1, false⟩,
   ⟨2355, 2371, 512, 44, 12, 1, false⟩, ⟨2371, 2387, 512, 44, 12, 1, false⟩,
   ⟨2387, 2403, 512, 44, 11, 1, false⟩, ⟨2403, 2419, 512, 44, 11, 1, false⟩,
   ⟨2419, 2435, 512, 44, 11, 1, false⟩, ⟨2435, 2451, 512, 44, 11, 1, false⟩,
   ⟨2451, 2467, 512, 44, 10, 1, false⟩, ⟨2467, 2499, 512, 44, 13, 1, false⟩,
   ⟨2499, 2507, 512, 44, 9, 1, false⟩]
private theorem m5b_29a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_29a_pPos m5b_29a_pNeg m5b_29a_pPosCol m5b_29a_pNegCol
      1021 1024 2590 2595 2000 2 48 1 2507 512 1715 512 m5b_29a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od2_g0_52 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_29a_od2_g0 :
    OnRect 1021 1024 2590 2595 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_29a_alpha 48 1 2
        1715 512 2507 512) :=
  m5b_29a_gOddSeg 2 1715 512 (by decide) 2507 512 (by decide)
    m5b_29a_od2_g0_boxes rfl m5b_29a_od2_g0_ok

private theorem m5b_29a_od3_g0_0 :
    m5b_29a_odBoxOk 3
      ⟨4237, 4301, 1024, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_1 :
    m5b_29a_odBoxOk 3
      ⟨4301, 4333, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_2 :
    m5b_29a_odBoxOk 3
      ⟨4333, 4365, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_3 :
    m5b_29a_odBoxOk 3
      ⟨4365, 4397, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_4 :
    m5b_29a_odBoxOk 3
      ⟨4397, 4429, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_5 :
    m5b_29a_odBoxOk 3
      ⟨4429, 4461, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_6 :
    m5b_29a_odBoxOk 3
      ⟨4461, 4493, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_7 :
    m5b_29a_odBoxOk 3
      ⟨4493, 4525, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_8 :
    m5b_29a_odBoxOk 3
      ⟨4525, 4557, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_9 :
    m5b_29a_odBoxOk 3
      ⟨4557, 4589, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_10 :
    m5b_29a_odBoxOk 3
      ⟨4589, 4621, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_11 :
    m5b_29a_odBoxOk 3
      ⟨4621, 4637, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_12 :
    m5b_29a_odBoxOk 3
      ⟨4637, 4653, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_13 :
    m5b_29a_odBoxOk 3
      ⟨4653, 4669, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_14 :
    m5b_29a_odBoxOk 3
      ⟨4669, 4685, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_15 :
    m5b_29a_odBoxOk 3
      ⟨4685, 4701, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_16 :
    m5b_29a_odBoxOk 3
      ⟨4701, 4717, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_17 :
    m5b_29a_odBoxOk 3
      ⟨4717, 4733, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_18 :
    m5b_29a_odBoxOk 3
      ⟨4733, 4749, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_19 :
    m5b_29a_odBoxOk 3
      ⟨4749, 4765, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_20 :
    m5b_29a_odBoxOk 3
      ⟨4765, 4797, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_21 :
    m5b_29a_odBoxOk 3
      ⟨4797, 4829, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_22 :
    m5b_29a_odBoxOk 3
      ⟨4829, 4861, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_23 :
    m5b_29a_odBoxOk 3
      ⟨4861, 4893, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_24 :
    m5b_29a_odBoxOk 3
      ⟨4893, 4925, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_25 :
    m5b_29a_odBoxOk 3
      ⟨4925, 4957, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_26 :
    m5b_29a_odBoxOk 3
      ⟨4957, 4989, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od3_g0_27 :
    m5b_29a_odBoxOk 3
      ⟨4989, 5021, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_29a_od3_g0_boxes : List OddFastBox :=
  [⟨4237, 4301, 1024, 44, 13, 4, true⟩, ⟨4301, 4333, 1024, 44, 11, 1, true⟩,
   ⟨4333, 4365, 1024, 44, 11, 1, true⟩, ⟨4365, 4397, 1024, 44, 11, 1, true⟩,
   ⟨4397, 4429, 1024, 44, 11, 1, true⟩, ⟨4429, 4461, 1024, 44, 12, 1, true⟩,
   ⟨4461, 4493, 1024, 44, 12, 1, true⟩, ⟨4493, 4525, 1024, 44, 12, 1, true⟩,
   ⟨4525, 4557, 1024, 44, 13, 1, true⟩, ⟨4557, 4589, 1024, 44, 13, 1, true⟩,
   ⟨4589, 4621, 1024, 44, 13, 1, true⟩, ⟨4621, 4637, 1024, 44, 12, 1, false⟩,
   ⟨4637, 4653, 1024, 44, 12, 1, false⟩, ⟨4653, 4669, 1024, 44, 12, 1, false⟩,
   ⟨4669, 4685, 1024, 44, 12, 1, false⟩, ⟨4685, 4701, 1024, 44, 12, 1, false⟩,
   ⟨4701, 4717, 1024, 44, 12, 1, false⟩, ⟨4717, 4733, 1024, 44, 12, 1, false⟩,
   ⟨4733, 4749, 1024, 44, 12, 1, false⟩, ⟨4749, 4765, 1024, 44, 11, 1, false⟩,
   ⟨4765, 4797, 1024, 44, 14, 1, false⟩, ⟨4797, 4829, 1024, 44, 13, 1, false⟩,
   ⟨4829, 4861, 1024, 44, 12, 1, false⟩, ⟨4861, 4893, 1024, 44, 11, 1, false⟩,
   ⟨4893, 4925, 1024, 44, 11, 1, false⟩, ⟨4925, 4957, 1024, 44, 11, 1, false⟩,
   ⟨4957, 4989, 1024, 44, 11, 1, false⟩, ⟨4989, 5021, 1024, 44, 10, 1, false⟩]
private theorem m5b_29a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_29a_pPos m5b_29a_pNeg m5b_29a_pPosCol m5b_29a_pNegCol
      1021 1024 2590 2595 2000 3 48 1 5021 1024 4237 1024 m5b_29a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od3_g0_27 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_29a_od3_g0 :
    OnRect 1021 1024 2590 2595 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_29a_alpha 48 1 3
        4237 1024 5021 1024) :=
  m5b_29a_gOddSeg 3 4237 1024 (by decide) 5021 1024 (by decide)
    m5b_29a_od3_g0_boxes rfl m5b_29a_od3_g0_ok

private theorem m5b_29a_od4_g0_0 :
    m5b_29a_odBoxOk 4
      ⟨3036, 3053, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od4_g0_1 :
    m5b_29a_odBoxOk 4
      ⟨3053, 3070, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od4_g0_2 :
    m5b_29a_odBoxOk 4
      ⟨6140, 6157, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od4_g0_3 :
    m5b_29a_odBoxOk 4
      ⟨6157, 6174, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od4_g0_4 :
    m5b_29a_odBoxOk 4
      ⟨6174, 6191, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od4_g0_5 :
    m5b_29a_odBoxOk 4
      ⟨6191, 6208, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od4_g0_6 :
    m5b_29a_odBoxOk 4
      ⟨6208, 6225, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od4_g0_7 :
    m5b_29a_odBoxOk 4
      ⟨6225, 6242, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od4_g0_8 :
    m5b_29a_odBoxOk 4
      ⟨6242, 6259, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od4_g0_9 :
    m5b_29a_odBoxOk 4
      ⟨6259, 6293, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od4_g0_10 :
    m5b_29a_odBoxOk 4
      ⟨12586, 12637, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od4_g0_11 :
    m5b_29a_odBoxOk 4
      ⟨12637, 12688, 2048, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_29a_od4_g0_boxes : List OddFastBox :=
  [⟨3036, 3053, 512, 43, 11, 1, false⟩, ⟨3053, 3070, 512, 43, 13, 1, false⟩,
   ⟨6140, 6157, 1024, 43, 11, 1, false⟩, ⟨6157, 6174, 1024, 42, 12, 1, false⟩,
   ⟨6174, 6191, 1024, 42, 12, 1, false⟩, ⟨6191, 6208, 1024, 42, 12, 1, false⟩,
   ⟨6208, 6225, 1024, 42, 12, 1, false⟩, ⟨6225, 6242, 1024, 42, 12, 1, false⟩,
   ⟨6242, 6259, 1024, 42, 11, 1, false⟩, ⟨6259, 6293, 1024, 42, 13, 1, false⟩,
   ⟨12586, 12637, 2048, 42, 11, 1, false⟩, ⟨12637, 12688, 2048, 42, 10, 1, false⟩]
private theorem m5b_29a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_29a_pPos m5b_29a_pNeg m5b_29a_pPosCol m5b_29a_pNegCol
      1021 1024 2590 2595 2000 4 48 1 12688 2048 3036 512 m5b_29a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od4_g0_11 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_29a_od4_g0 :
    OnRect 1021 1024 2590 2595 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_29a_alpha 48 1 4
        3036 512 12688 2048) :=
  m5b_29a_gOddSeg 4 3036 512 (by decide) 12688 2048 (by decide)
    m5b_29a_od4_g0_boxes rfl m5b_29a_od4_g0_ok

private theorem m5b_29a_od5_g0_0 :
    m5b_29a_odBoxOk 5
      ⟨3465, 3485, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od5_g0_1 :
    m5b_29a_odBoxOk 5
      ⟨3485, 3505, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od5_g0_2 :
    m5b_29a_odBoxOk 5
      ⟨3505, 3515, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od5_g0_3 :
    m5b_29a_odBoxOk 5
      ⟨3515, 3525, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od5_g0_4 :
    m5b_29a_odBoxOk 5
      ⟨3525, 3535, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od5_g0_5 :
    m5b_29a_odBoxOk 5
      ⟨3535, 3545, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od5_g0_6 :
    m5b_29a_odBoxOk 5
      ⟨3545, 3555, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od5_g0_7 :
    m5b_29a_odBoxOk 5
      ⟨3555, 3565, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od5_g0_8 :
    m5b_29a_odBoxOk 5
      ⟨3565, 3575, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od5_g0_9 :
    m5b_29a_odBoxOk 5
      ⟨3575, 3585, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od5_g0_10 :
    m5b_29a_odBoxOk 5
      ⟨3585, 3595, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od5_g0_11 :
    m5b_29a_odBoxOk 5
      ⟨3595, 3605, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_29a_od5_g0_12 :
    m5b_29a_odBoxOk 5
      ⟨3605, 3625, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def m5b_29a_od5_g0_boxes : List OddFastBox :=
  [⟨3465, 3485, 512, 42, 12, 1, false⟩, ⟨3485, 3505, 512, 42, 13, 1, false⟩,
   ⟨3505, 3515, 512, 42, 10, 1, false⟩, ⟨3515, 3525, 512, 42, 10, 1, false⟩,
   ⟨3525, 3535, 512, 42, 10, 1, false⟩, ⟨3535, 3545, 512, 42, 10, 1, false⟩,
   ⟨3545, 3555, 512, 42, 10, 1, false⟩, ⟨3555, 3565, 512, 42, 10, 1, false⟩,
   ⟨3565, 3575, 512, 42, 10, 1, false⟩, ⟨3575, 3585, 512, 42, 10, 1, false⟩,
   ⟨3585, 3595, 512, 41, 10, 1, false⟩, ⟨3595, 3605, 512, 41, 10, 1, false⟩,
   ⟨3605, 3625, 512, 41, 13, 1, false⟩]
private theorem m5b_29a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_29a_pPos m5b_29a_pNeg m5b_29a_pPosCol m5b_29a_pNegCol
      1021 1024 2590 2595 2000 5 48 1 3625 512 3465 512 m5b_29a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_29a_od5_g0_12 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_29a_od5_g0 :
    OnRect 1021 1024 2590 2595 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_29a_alpha 48 1 5
        3465 512 3625 512) :=
  m5b_29a_gOddSeg 5 3465 512 (by decide) 3625 512 (by decide)
    m5b_29a_od5_g0_boxes rfl m5b_29a_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
