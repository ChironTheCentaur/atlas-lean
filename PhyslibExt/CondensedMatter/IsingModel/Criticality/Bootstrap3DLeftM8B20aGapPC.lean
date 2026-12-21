/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20aCore

/-!
# Tile-level gap boxes for `m8b_20a` (windows the parent `pcp043` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m8b_20a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m8b_20a_m11 m8b_20a_m12 m8b_20a_m22
      m8b_20a_m11Col m8b_20a_m12Col m8b_20a_m22Col
      m8b_20a_hsI m8b_20a_hσI m8b_20a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2600 2605 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_20a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_20a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m8b_20a_m11 m8b_20a_m12 m8b_20a_m22
    m8b_20a_m11Col m8b_20a_m12Col m8b_20a_m22Col
    (by decide) (by decide) (by decide) m8b_20a_mat_ok
    m8b_20a_m11Col_ok m8b_20a_m12Col_ok m8b_20a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m8b_20a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m8b_20a_pPos m8b_20a_pNeg
      m8b_20a_pPosCol m8b_20a_pNegCol
      1032 1034 2600 2605 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2600 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_20a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m8b_20a_δ0I.Mem s35_scale
      (((2600 + 2605 - (1032 + 1034) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m8b_20a_hδI.Mem s35_scale
      (((2605 - 2600 + (1034 - 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_20a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_20a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m8b_20a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m8b_20a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_20a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m8b_20a_psi_ok
    m8b_20a_pPosCol_ok m8b_20a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m8b_20a_od0_g0_0 :
    m8b_20a_odBoxOk 0
      ⟨192, 195, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_20a_od0_g0_boxes : List OddFastBox :=
  [⟨192, 195, 64, 45, 10, 1, false⟩]
private theorem m8b_20a_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_20a_pPos m8b_20a_pNeg m8b_20a_pPosCol m8b_20a_pNegCol
      1032 1034 2600 2605 2000 0 48 1 195 64 192 64 m8b_20a_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_20a_od0_g0 :
    OnRect 1032 1034 2600 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_20a_alpha 48 1 0
        192 64 195 64) :=
  m8b_20a_gOddSeg 0 192 64 (by decide) 195 64 (by decide)
    m8b_20a_od0_g0_boxes rfl m8b_20a_od0_g0_ok

private theorem m8b_20a_od1_g0_0 :
    m8b_20a_odBoxOk 1
      ⟨128, 129, 64, 46, 11, 1, true⟩ = true := by
  decide +kernel
private def m8b_20a_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 11, 1, true⟩]
private theorem m8b_20a_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_20a_pPos m8b_20a_pNeg m8b_20a_pPosCol m8b_20a_pNegCol
      1032 1034 2600 2605 2000 1 48 1 129 64 128 64 m8b_20a_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_20a_od1_g0 :
    OnRect 1032 1034 2600 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_20a_alpha 48 1 1
        128 64 129 64) :=
  m8b_20a_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    m8b_20a_od1_g0_boxes rfl m8b_20a_od1_g0_ok

private theorem m8b_20a_od2_g0_0 :
    m8b_20a_odBoxOk 2
      ⟨1651, 1683, 512, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_1 :
    m8b_20a_odBoxOk 2
      ⟨1683, 1715, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_2 :
    m8b_20a_odBoxOk 2
      ⟨1715, 1747, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_3 :
    m8b_20a_odBoxOk 2
      ⟨1747, 1779, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_4 :
    m8b_20a_odBoxOk 2
      ⟨1779, 1811, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_5 :
    m8b_20a_odBoxOk 2
      ⟨1811, 1827, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_6 :
    m8b_20a_odBoxOk 2
      ⟨1827, 1843, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_7 :
    m8b_20a_odBoxOk 2
      ⟨1843, 1859, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_8 :
    m8b_20a_odBoxOk 2
      ⟨1859, 1875, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_9 :
    m8b_20a_odBoxOk 2
      ⟨1875, 1891, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_10 :
    m8b_20a_odBoxOk 2
      ⟨1891, 1907, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_11 :
    m8b_20a_odBoxOk 2
      ⟨1907, 1923, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_12 :
    m8b_20a_odBoxOk 2
      ⟨1923, 1939, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_13 :
    m8b_20a_odBoxOk 2
      ⟨1939, 1955, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_14 :
    m8b_20a_odBoxOk 2
      ⟨1955, 1971, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_15 :
    m8b_20a_odBoxOk 2
      ⟨1971, 1987, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_16 :
    m8b_20a_odBoxOk 2
      ⟨1987, 2003, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_17 :
    m8b_20a_odBoxOk 2
      ⟨2003, 2019, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_18 :
    m8b_20a_odBoxOk 2
      ⟨2019, 2035, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_19 :
    m8b_20a_odBoxOk 2
      ⟨2035, 2051, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_20 :
    m8b_20a_odBoxOk 2
      ⟨2051, 2067, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_21 :
    m8b_20a_odBoxOk 2
      ⟨2067, 2083, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_22 :
    m8b_20a_odBoxOk 2
      ⟨2083, 2099, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_23 :
    m8b_20a_odBoxOk 2
      ⟨2099, 2115, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_24 :
    m8b_20a_odBoxOk 2
      ⟨2115, 2131, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_25 :
    m8b_20a_odBoxOk 2
      ⟨2131, 2147, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_26 :
    m8b_20a_odBoxOk 2
      ⟨2147, 2163, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_27 :
    m8b_20a_odBoxOk 2
      ⟨2163, 2179, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_28 :
    m8b_20a_odBoxOk 2
      ⟨2179, 2195, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_29 :
    m8b_20a_odBoxOk 2
      ⟨2195, 2211, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_30 :
    m8b_20a_odBoxOk 2
      ⟨2211, 2227, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_31 :
    m8b_20a_odBoxOk 2
      ⟨2227, 2243, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_32 :
    m8b_20a_odBoxOk 2
      ⟨2243, 2259, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_33 :
    m8b_20a_odBoxOk 2
      ⟨2259, 2275, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_34 :
    m8b_20a_odBoxOk 2
      ⟨2275, 2291, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_35 :
    m8b_20a_odBoxOk 2
      ⟨2291, 2307, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_36 :
    m8b_20a_odBoxOk 2
      ⟨2307, 2323, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_37 :
    m8b_20a_odBoxOk 2
      ⟨2323, 2339, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_38 :
    m8b_20a_odBoxOk 2
      ⟨2339, 2355, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_39 :
    m8b_20a_odBoxOk 2
      ⟨2355, 2371, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_40 :
    m8b_20a_odBoxOk 2
      ⟨2371, 2387, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_41 :
    m8b_20a_odBoxOk 2
      ⟨2387, 2403, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_42 :
    m8b_20a_odBoxOk 2
      ⟨2403, 2419, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_43 :
    m8b_20a_odBoxOk 2
      ⟨2419, 2435, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_44 :
    m8b_20a_odBoxOk 2
      ⟨2435, 2451, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_45 :
    m8b_20a_odBoxOk 2
      ⟨2451, 2467, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_46 :
    m8b_20a_odBoxOk 2
      ⟨2467, 2483, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_47 :
    m8b_20a_odBoxOk 2
      ⟨2483, 2499, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_48 :
    m8b_20a_odBoxOk 2
      ⟨2499, 2515, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_49 :
    m8b_20a_odBoxOk 2
      ⟨2515, 2531, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_50 :
    m8b_20a_odBoxOk 2
      ⟨2531, 2547, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_51 :
    m8b_20a_odBoxOk 2
      ⟨2547, 2563, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_52 :
    m8b_20a_odBoxOk 2
      ⟨2563, 2579, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_53 :
    m8b_20a_odBoxOk 2
      ⟨2579, 2595, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_54 :
    m8b_20a_odBoxOk 2
      ⟨2595, 2611, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_55 :
    m8b_20a_odBoxOk 2
      ⟨2611, 2627, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_56 :
    m8b_20a_odBoxOk 2
      ⟨2627, 2643, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_57 :
    m8b_20a_odBoxOk 2
      ⟨2643, 2659, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_58 :
    m8b_20a_odBoxOk 2
      ⟨2659, 2675, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_59 :
    m8b_20a_odBoxOk 2
      ⟨2675, 2707, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_60 :
    m8b_20a_odBoxOk 2
      ⟨2707, 2739, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_61 :
    m8b_20a_odBoxOk 2
      ⟨2739, 2771, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_62 :
    m8b_20a_odBoxOk 2
      ⟨2771, 2791, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od2_g0_63 :
    m8b_20a_odBoxOk 2
      ⟨2791, 2811, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private def m8b_20a_od2_g0_boxes : List OddFastBox :=
  [⟨1651, 1683, 512, 45, 11, 1, true⟩, ⟨1683, 1715, 512, 45, 12, 1, true⟩,
   ⟨1715, 1747, 512, 45, 12, 1, true⟩, ⟨1747, 1779, 512, 45, 13, 1, true⟩,
   ⟨1779, 1811, 512, 45, 13, 1, true⟩, ⟨1811, 1827, 512, 45, 11, 1, false⟩,
   ⟨1827, 1843, 512, 45, 11, 1, false⟩, ⟨1843, 1859, 512, 45, 11, 1, false⟩,
   ⟨1859, 1875, 512, 45, 11, 1, false⟩, ⟨1875, 1891, 512, 45, 11, 1, false⟩,
   ⟨1891, 1907, 512, 45, 11, 1, false⟩, ⟨1907, 1923, 512, 45, 11, 1, false⟩,
   ⟨1923, 1939, 512, 45, 11, 1, false⟩, ⟨1939, 1955, 512, 45, 11, 1, false⟩,
   ⟨1955, 1971, 512, 45, 11, 1, false⟩, ⟨1971, 1987, 512, 45, 11, 1, false⟩,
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
   ⟨2403, 2419, 512, 44, 11, 1, false⟩, ⟨2419, 2435, 512, 44, 11, 1, false⟩,
   ⟨2435, 2451, 512, 44, 11, 1, false⟩, ⟨2451, 2467, 512, 44, 11, 1, false⟩,
   ⟨2467, 2483, 512, 44, 10, 1, false⟩, ⟨2483, 2499, 512, 44, 10, 1, false⟩,
   ⟨2499, 2515, 512, 44, 10, 1, false⟩, ⟨2515, 2531, 512, 44, 10, 1, false⟩,
   ⟨2531, 2547, 512, 44, 10, 1, false⟩, ⟨2547, 2563, 512, 44, 10, 1, false⟩,
   ⟨2563, 2579, 512, 43, 10, 1, false⟩, ⟨2579, 2595, 512, 43, 10, 1, false⟩,
   ⟨2595, 2611, 512, 43, 10, 1, false⟩, ⟨2611, 2627, 512, 43, 10, 1, false⟩,
   ⟨2627, 2643, 512, 43, 9, 1, false⟩, ⟨2643, 2659, 512, 43, 9, 1, false⟩,
   ⟨2659, 2675, 512, 43, 9, 1, false⟩, ⟨2675, 2707, 512, 43, 13, 1, false⟩,
   ⟨2707, 2739, 512, 43, 12, 1, false⟩, ⟨2739, 2771, 512, 43, 11, 1, false⟩,
   ⟨2771, 2791, 512, 43, 9, 1, false⟩, ⟨2791, 2811, 512, 43, 9, 1, false⟩]
private theorem m8b_20a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_20a_pPos m8b_20a_pNeg m8b_20a_pPosCol m8b_20a_pNegCol
      1032 1034 2600 2605 2000 2 48 1 2811 512 1651 512 m8b_20a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od2_g0_63 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_20a_od2_g0 :
    OnRect 1032 1034 2600 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_20a_alpha 48 1 2
        1651 512 2811 512) :=
  m8b_20a_gOddSeg 2 1651 512 (by decide) 2811 512 (by decide)
    m8b_20a_od2_g0_boxes rfl m8b_20a_od2_g0_ok

private theorem m8b_20a_od3_g0_0 :
    m8b_20a_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_1 :
    m8b_20a_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_2 :
    m8b_20a_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_3 :
    m8b_20a_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_4 :
    m8b_20a_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_5 :
    m8b_20a_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_6 :
    m8b_20a_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_7 :
    m8b_20a_odBoxOk 3
      ⟨135, 136, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_8 :
    m8b_20a_odBoxOk 3
      ⟨272, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_9 :
    m8b_20a_odBoxOk 3
      ⟨273, 274, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_10 :
    m8b_20a_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_11 :
    m8b_20a_odBoxOk 3
      ⟨275, 276, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_12 :
    m8b_20a_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_13 :
    m8b_20a_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_14 :
    m8b_20a_odBoxOk 3
      ⟨278, 279, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_15 :
    m8b_20a_odBoxOk 3
      ⟨279, 280, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_16 :
    m8b_20a_odBoxOk 3
      ⟨280, 281, 64, 44, 18, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_17 :
    m8b_20a_odBoxOk 3
      ⟨562, 563, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_18 :
    m8b_20a_odBoxOk 3
      ⟨563, 564, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_19 :
    m8b_20a_odBoxOk 3
      ⟨564, 565, 128, 44, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_20 :
    m8b_20a_odBoxOk 3
      ⟨565, 566, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_21 :
    m8b_20a_odBoxOk 3
      ⟨566, 567, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_22 :
    m8b_20a_odBoxOk 3
      ⟨567, 568, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_23 :
    m8b_20a_odBoxOk 3
      ⟨1136, 1137, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_24 :
    m8b_20a_odBoxOk 3
      ⟨1137, 1138, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_25 :
    m8b_20a_odBoxOk 3
      ⟨1138, 1139, 256, 50, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_26 :
    m8b_20a_odBoxOk 3
      ⟨1139, 1140, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_27 :
    m8b_20a_odBoxOk 3
      ⟨1140, 1141, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_28 :
    m8b_20a_odBoxOk 3
      ⟨1141, 1142, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_29 :
    m8b_20a_odBoxOk 3
      ⟨1142, 1143, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_30 :
    m8b_20a_odBoxOk 3
      ⟨1143, 1144, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_31 :
    m8b_20a_odBoxOk 3
      ⟨1144, 1145, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_32 :
    m8b_20a_odBoxOk 3
      ⟨1145, 1146, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_33 :
    m8b_20a_odBoxOk 3
      ⟨1146, 1147, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_34 :
    m8b_20a_odBoxOk 3
      ⟨1147, 1148, 256, 50, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_35 :
    m8b_20a_odBoxOk 3
      ⟨1148, 1149, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_36 :
    m8b_20a_odBoxOk 3
      ⟨1149, 1151, 256, 44, 17, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_37 :
    m8b_20a_odBoxOk 3
      ⟨1151, 1153, 256, 44, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_38 :
    m8b_20a_odBoxOk 3
      ⟨2306, 2307, 512, 50, 18, 2, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_39 :
    m8b_20a_odBoxOk 3
      ⟨2307, 2308, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_40 :
    m8b_20a_odBoxOk 3
      ⟨1154, 1155, 256, 50, 17, 2, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_41 :
    m8b_20a_odBoxOk 3
      ⟨1155, 1156, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_42 :
    m8b_20a_odBoxOk 3
      ⟨1156, 1157, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_43 :
    m8b_20a_odBoxOk 3
      ⟨1157, 1158, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_44 :
    m8b_20a_odBoxOk 3
      ⟨1158, 1159, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_45 :
    m8b_20a_odBoxOk 3
      ⟨1159, 1161, 256, 44, 17, 2, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_46 :
    m8b_20a_odBoxOk 3
      ⟨1161, 1163, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_47 :
    m8b_20a_odBoxOk 3
      ⟨1163, 1165, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_48 :
    m8b_20a_odBoxOk 3
      ⟨1165, 1167, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_49 :
    m8b_20a_odBoxOk 3
      ⟨1167, 1169, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_50 :
    m8b_20a_odBoxOk 3
      ⟨1169, 1171, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_51 :
    m8b_20a_odBoxOk 3
      ⟨1171, 1173, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_52 :
    m8b_20a_odBoxOk 3
      ⟨1173, 1175, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_53 :
    m8b_20a_odBoxOk 3
      ⟨1175, 1177, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_54 :
    m8b_20a_odBoxOk 3
      ⟨1177, 1179, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_55 :
    m8b_20a_odBoxOk 3
      ⟨1179, 1183, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_56 :
    m8b_20a_odBoxOk 3
      ⟨1183, 1187, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_57 :
    m8b_20a_odBoxOk 3
      ⟨1187, 1191, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_58 :
    m8b_20a_odBoxOk 3
      ⟨1191, 1195, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_59 :
    m8b_20a_odBoxOk 3
      ⟨1195, 1199, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_60 :
    m8b_20a_odBoxOk 3
      ⟨1199, 1203, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_61 :
    m8b_20a_odBoxOk 3
      ⟨1203, 1207, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_62 :
    m8b_20a_odBoxOk 3
      ⟨1207, 1211, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_63 :
    m8b_20a_odBoxOk 3
      ⟨1211, 1215, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_64 :
    m8b_20a_odBoxOk 3
      ⟨1215, 1219, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_65 :
    m8b_20a_odBoxOk 3
      ⟨1219, 1223, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_66 :
    m8b_20a_odBoxOk 3
      ⟨1223, 1227, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_67 :
    m8b_20a_odBoxOk 3
      ⟨1227, 1231, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_68 :
    m8b_20a_odBoxOk 3
      ⟨1231, 1235, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_69 :
    m8b_20a_odBoxOk 3
      ⟨1235, 1243, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_70 :
    m8b_20a_odBoxOk 3
      ⟨1243, 1251, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_71 :
    m8b_20a_odBoxOk 3
      ⟨1251, 1259, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_72 :
    m8b_20a_odBoxOk 3
      ⟨1259, 1267, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_73 :
    m8b_20a_odBoxOk 3
      ⟨1267, 1275, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_74 :
    m8b_20a_odBoxOk 3
      ⟨1275, 1283, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_75 :
    m8b_20a_odBoxOk 3
      ⟨1283, 1291, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_76 :
    m8b_20a_odBoxOk 3
      ⟨1291, 1299, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_77 :
    m8b_20a_odBoxOk 3
      ⟨1299, 1307, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_78 :
    m8b_20a_odBoxOk 3
      ⟨1307, 1315, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_79 :
    m8b_20a_odBoxOk 3
      ⟨1315, 1323, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_80 :
    m8b_20a_odBoxOk 3
      ⟨1323, 1331, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_81 :
    m8b_20a_odBoxOk 3
      ⟨1331, 1339, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_82 :
    m8b_20a_odBoxOk 3
      ⟨1339, 1347, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_83 :
    m8b_20a_odBoxOk 3
      ⟨1347, 1355, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_84 :
    m8b_20a_odBoxOk 3
      ⟨1355, 1363, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_85 :
    m8b_20a_odBoxOk 3
      ⟨1363, 1371, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_86 :
    m8b_20a_odBoxOk 3
      ⟨1371, 1379, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_87 :
    m8b_20a_odBoxOk 3
      ⟨1379, 1395, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_88 :
    m8b_20a_odBoxOk 3
      ⟨1395, 1411, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_89 :
    m8b_20a_odBoxOk 3
      ⟨1411, 1427, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_90 :
    m8b_20a_odBoxOk 3
      ⟨1427, 1443, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_91 :
    m8b_20a_odBoxOk 3
      ⟨1443, 1459, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_g0_92 :
    m8b_20a_odBoxOk 3
      ⟨1459, 1476, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_20a_od3_g0_boxes_c0 : List OddFastBox :=
  [⟨128, 129, 32, 44, 12, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 14, 1, true⟩, ⟨135, 136, 32, 44, 15, 1, true⟩,
   ⟨272, 273, 64, 44, 13, 1, true⟩, ⟨273, 274, 64, 44, 13, 1, true⟩,
   ⟨274, 275, 64, 44, 13, 1, true⟩, ⟨275, 276, 64, 44, 14, 1, true⟩,
   ⟨276, 277, 64, 44, 14, 1, true⟩, ⟨277, 278, 64, 44, 14, 1, true⟩,
   ⟨278, 279, 64, 44, 15, 1, true⟩, ⟨279, 280, 64, 44, 16, 1, true⟩,
   ⟨280, 281, 64, 44, 18, 4, true⟩, ⟨562, 563, 128, 44, 15, 1, true⟩,
   ⟨563, 564, 128, 44, 16, 1, true⟩, ⟨564, 565, 128, 44, 18, 1, true⟩,
   ⟨565, 566, 128, 44, 15, 4, true⟩, ⟨566, 567, 128, 44, 16, 4, true⟩,
   ⟨567, 568, 128, 44, 16, 5, true⟩, ⟨1136, 1137, 256, 50, 16, 4, true⟩,
   ⟨1137, 1138, 256, 50, 16, 4, true⟩, ⟨1138, 1139, 256, 50, 17, 4, true⟩,
   ⟨1139, 1140, 256, 50, 16, 5, true⟩, ⟨1140, 1141, 256, 50, 16, 5, true⟩,
   ⟨1141, 1142, 256, 50, 16, 5, true⟩, ⟨1142, 1143, 256, 50, 16, 5, true⟩,
   ⟨1143, 1144, 256, 50, 16, 5, true⟩, ⟨1144, 1145, 256, 50, 16, 5, true⟩,
   ⟨1145, 1146, 256, 50, 16, 5, true⟩, ⟨1146, 1147, 256, 50, 16, 5, true⟩,
   ⟨1147, 1148, 256, 50, 17, 4, true⟩, ⟨1148, 1149, 256, 50, 16, 4, true⟩,
   ⟨1149, 1151, 256, 44, 17, 5, true⟩, ⟨1151, 1153, 256, 44, 16, 5, true⟩,
   ⟨2306, 2307, 512, 50, 18, 2, false⟩, ⟨2307, 2308, 512, 50, 17, 1, false⟩,
   ⟨1154, 1155, 256, 50, 17, 2, false⟩, ⟨1155, 1156, 256, 50, 17, 1, false⟩,
   ⟨1156, 1157, 256, 50, 16, 1, false⟩, ⟨1157, 1158, 256, 50, 16, 1, false⟩,
   ⟨1158, 1159, 256, 50, 15, 1, false⟩, ⟨1159, 1161, 256, 44, 17, 2, false⟩,
   ⟨1161, 1163, 256, 44, 16, 1, false⟩, ⟨1163, 1165, 256, 44, 15, 1, false⟩,
   ⟨1165, 1167, 256, 44, 15, 1, false⟩, ⟨1167, 1169, 256, 44, 14, 1, false⟩,
   ⟨1169, 1171, 256, 44, 14, 1, false⟩, ⟨1171, 1173, 256, 44, 14, 1, false⟩,
   ⟨1173, 1175, 256, 44, 14, 1, false⟩, ⟨1175, 1177, 256, 44, 14, 1, false⟩,
   ⟨1177, 1179, 256, 44, 14, 1, false⟩, ⟨1179, 1183, 256, 44, 16, 1, false⟩,
   ⟨1183, 1187, 256, 44, 14, 1, false⟩, ⟨1187, 1191, 256, 44, 14, 1, false⟩,
   ⟨1191, 1195, 256, 44, 14, 1, false⟩, ⟨1195, 1199, 256, 44, 13, 1, false⟩]
private def m8b_20a_od3_g0_boxes_c1 : List OddFastBox :=
  [⟨1199, 1203, 256, 44, 13, 1, false⟩, ⟨1203, 1207, 256, 44, 13, 1, false⟩,
   ⟨1207, 1211, 256, 44, 13, 1, false⟩, ⟨1211, 1215, 256, 44, 12, 1, false⟩,
   ⟨1215, 1219, 256, 44, 12, 1, false⟩, ⟨1219, 1223, 256, 44, 12, 1, false⟩,
   ⟨1223, 1227, 256, 44, 12, 1, false⟩, ⟨1227, 1231, 256, 44, 12, 1, false⟩,
   ⟨1231, 1235, 256, 44, 12, 1, false⟩, ⟨1235, 1243, 256, 44, 14, 1, false⟩,
   ⟨1243, 1251, 256, 44, 13, 1, false⟩, ⟨1251, 1259, 256, 44, 13, 1, false⟩,
   ⟨1259, 1267, 256, 44, 12, 1, false⟩, ⟨1267, 1275, 256, 44, 12, 1, false⟩,
   ⟨1275, 1283, 256, 44, 12, 1, false⟩, ⟨1283, 1291, 256, 43, 12, 1, false⟩,
   ⟨1291, 1299, 256, 43, 12, 1, false⟩, ⟨1299, 1307, 256, 43, 12, 1, false⟩,
   ⟨1307, 1315, 256, 43, 11, 1, false⟩, ⟨1315, 1323, 256, 43, 11, 1, false⟩,
   ⟨1323, 1331, 256, 43, 11, 1, false⟩, ⟨1331, 1339, 256, 43, 11, 1, false⟩,
   ⟨1339, 1347, 256, 43, 11, 1, false⟩, ⟨1347, 1355, 256, 43, 10, 1, false⟩,
   ⟨1355, 1363, 256, 43, 10, 1, false⟩, ⟨1363, 1371, 256, 43, 10, 1, false⟩,
   ⟨1371, 1379, 256, 43, 10, 1, false⟩, ⟨1379, 1395, 256, 43, 13, 1, false⟩,
   ⟨1395, 1411, 256, 43, 12, 1, false⟩, ⟨1411, 1427, 256, 43, 11, 1, false⟩,
   ⟨1427, 1443, 256, 43, 11, 1, false⟩, ⟨1443, 1459, 256, 43, 10, 1, false⟩,
   ⟨1459, 1476, 256, 43, 10, 1, false⟩]
private def m8b_20a_od3_g0_boxes : List OddFastBox :=
  m8b_20a_od3_g0_boxes_c0 ++ m8b_20a_od3_g0_boxes_c1
private theorem m8b_20a_od3_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_20a_pPos m8b_20a_pNeg m8b_20a_pPosCol m8b_20a_pNegCol
      1032 1034 2600 2605 2000 3 48 1 1476 256
      1199 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_20a_pPos m8b_20a_pNeg m8b_20a_pPosCol m8b_20a_pNegCol
      1032 1034 2600 2605 2000 3 48 1 1476 256
      128 32 (m8b_20a_od3_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_59 <|
  hr
private theorem m8b_20a_od3_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_20a_pPos m8b_20a_pNeg m8b_20a_pPosCol m8b_20a_pNegCol
      1032 1034 2600 2605 2000 3 48 1 1476 256
      1199 256 m8b_20a_od3_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od3_g0_92 <|
  checkOddSegFast_nil (by decide)
private theorem m8b_20a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_20a_pPos m8b_20a_pNeg m8b_20a_pPosCol m8b_20a_pNegCol
      1032 1034 2600 2605 2000 3 48 1 1476 256
      128 32 m8b_20a_od3_g0_boxes = true :=
  m8b_20a_od3_g0_ok_s0 <|
  m8b_20a_od3_g0_ok_last

private theorem m8b_20a_od3_g0 :
    OnRect 1032 1034 2600 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_20a_alpha 48 1 3
        128 32 1476 256) :=
  m8b_20a_gOddSeg 3 128 32 (by decide) 1476 256 (by decide)
    m8b_20a_od3_g0_boxes rfl m8b_20a_od3_g0_ok

private theorem m8b_20a_od4_g0_0 :
    m8b_20a_odBoxOk 4
      ⟨2937, 2958, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_1 :
    m8b_20a_odBoxOk 4
      ⟨2958, 2979, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_2 :
    m8b_20a_odBoxOk 4
      ⟨2979, 3000, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_3 :
    m8b_20a_odBoxOk 4
      ⟨6000, 6021, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_4 :
    m8b_20a_odBoxOk 4
      ⟨6021, 6042, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_5 :
    m8b_20a_odBoxOk 4
      ⟨6042, 6063, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_6 :
    m8b_20a_odBoxOk 4
      ⟨6063, 6084, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_7 :
    m8b_20a_odBoxOk 4
      ⟨6084, 6105, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_8 :
    m8b_20a_odBoxOk 4
      ⟨6105, 6126, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_9 :
    m8b_20a_odBoxOk 4
      ⟨6126, 6147, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_10 :
    m8b_20a_odBoxOk 4
      ⟨6147, 6168, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_11 :
    m8b_20a_odBoxOk 4
      ⟨6168, 6189, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_12 :
    m8b_20a_odBoxOk 4
      ⟨6189, 6210, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_13 :
    m8b_20a_odBoxOk 4
      ⟨6210, 6231, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_14 :
    m8b_20a_odBoxOk 4
      ⟨6231, 6252, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_15 :
    m8b_20a_odBoxOk 4
      ⟨6252, 6273, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_16 :
    m8b_20a_odBoxOk 4
      ⟨6273, 6294, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_17 :
    m8b_20a_odBoxOk 4
      ⟨6294, 6315, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_18 :
    m8b_20a_odBoxOk 4
      ⟨6315, 6336, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_19 :
    m8b_20a_odBoxOk 4
      ⟨6336, 6357, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_20 :
    m8b_20a_odBoxOk 4
      ⟨6357, 6378, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_21 :
    m8b_20a_odBoxOk 4
      ⟨6378, 6399, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_22 :
    m8b_20a_odBoxOk 4
      ⟨6399, 6420, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_23 :
    m8b_20a_odBoxOk 4
      ⟨3210, 3231, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_24 :
    m8b_20a_odBoxOk 4
      ⟨3231, 3252, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od4_g0_25 :
    m8b_20a_odBoxOk 4
      ⟨3252, 3273, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_20a_od4_g0_boxes : List OddFastBox :=
  [⟨2937, 2958, 512, 43, 10, 1, false⟩, ⟨2958, 2979, 512, 43, 11, 1, false⟩,
   ⟨2979, 3000, 512, 43, 11, 1, false⟩, ⟨6000, 6021, 1024, 43, 10, 1, false⟩,
   ⟨6021, 6042, 1024, 43, 10, 1, false⟩, ⟨6042, 6063, 1024, 43, 10, 1, false⟩,
   ⟨6063, 6084, 1024, 43, 11, 1, false⟩, ⟨6084, 6105, 1024, 43, 11, 1, false⟩,
   ⟨6105, 6126, 1024, 43, 11, 1, false⟩, ⟨6126, 6147, 1024, 43, 11, 1, false⟩,
   ⟨6147, 6168, 1024, 42, 12, 1, false⟩, ⟨6168, 6189, 1024, 42, 12, 1, false⟩,
   ⟨6189, 6210, 1024, 42, 12, 1, false⟩, ⟨6210, 6231, 1024, 42, 12, 1, false⟩,
   ⟨6231, 6252, 1024, 42, 12, 1, false⟩, ⟨6252, 6273, 1024, 42, 12, 1, false⟩,
   ⟨6273, 6294, 1024, 42, 11, 1, false⟩, ⟨6294, 6315, 1024, 42, 11, 1, false⟩,
   ⟨6315, 6336, 1024, 42, 11, 1, false⟩, ⟨6336, 6357, 1024, 42, 11, 1, false⟩,
   ⟨6357, 6378, 1024, 42, 10, 1, false⟩, ⟨6378, 6399, 1024, 42, 10, 1, false⟩,
   ⟨6399, 6420, 1024, 42, 10, 1, false⟩, ⟨3210, 3231, 512, 42, 14, 1, false⟩,
   ⟨3231, 3252, 512, 42, 11, 1, false⟩, ⟨3252, 3273, 512, 42, 10, 1, false⟩]
private theorem m8b_20a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_20a_pPos m8b_20a_pNeg m8b_20a_pPosCol m8b_20a_pNegCol
      1032 1034 2600 2605 2000 4 48 1 3273 512 2937 512 m8b_20a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od4_g0_25 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_20a_od4_g0 :
    OnRect 1032 1034 2600 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_20a_alpha 48 1 4
        2937 512 3273 512) :=
  m8b_20a_gOddSeg 4 2937 512 (by decide) 3273 512 (by decide)
    m8b_20a_od4_g0_boxes rfl m8b_20a_od4_g0_ok

private theorem m8b_20a_od5_g0_0 :
    m8b_20a_odBoxOk 5
      ⟨6405, 6437, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_1 :
    m8b_20a_odBoxOk 5
      ⟨6437, 6469, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_2 :
    m8b_20a_odBoxOk 5
      ⟨6469, 6501, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_3 :
    m8b_20a_odBoxOk 5
      ⟨6501, 6533, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_4 :
    m8b_20a_odBoxOk 5
      ⟨6533, 6565, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_5 :
    m8b_20a_odBoxOk 5
      ⟨6565, 6597, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_6 :
    m8b_20a_odBoxOk 5
      ⟨6597, 6629, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_7 :
    m8b_20a_odBoxOk 5
      ⟨6629, 6661, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_8 :
    m8b_20a_odBoxOk 5
      ⟨6661, 6693, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_9 :
    m8b_20a_odBoxOk 5
      ⟨6693, 6725, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_10 :
    m8b_20a_odBoxOk 5
      ⟨6725, 6757, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_11 :
    m8b_20a_odBoxOk 5
      ⟨6757, 6789, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_12 :
    m8b_20a_odBoxOk 5
      ⟨6789, 6821, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_13 :
    m8b_20a_odBoxOk 5
      ⟨6821, 6853, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_14 :
    m8b_20a_odBoxOk 5
      ⟨6853, 6885, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_15 :
    m8b_20a_odBoxOk 5
      ⟨6885, 6917, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_16 :
    m8b_20a_odBoxOk 5
      ⟨6917, 6949, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_17 :
    m8b_20a_odBoxOk 5
      ⟨6949, 6981, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_18 :
    m8b_20a_odBoxOk 5
      ⟨6981, 7013, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_19 :
    m8b_20a_odBoxOk 5
      ⟨7013, 7045, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_20 :
    m8b_20a_odBoxOk 5
      ⟨7045, 7077, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_21 :
    m8b_20a_odBoxOk 5
      ⟨7077, 7109, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_22 :
    m8b_20a_odBoxOk 5
      ⟨7109, 7141, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_23 :
    m8b_20a_odBoxOk 5
      ⟨7141, 7173, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_24 :
    m8b_20a_odBoxOk 5
      ⟨7173, 7205, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_25 :
    m8b_20a_odBoxOk 5
      ⟨7205, 7237, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_26 :
    m8b_20a_odBoxOk 5
      ⟨7237, 7269, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_27 :
    m8b_20a_odBoxOk 5
      ⟨7269, 7301, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_28 :
    m8b_20a_odBoxOk 5
      ⟨7301, 7333, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_29 :
    m8b_20a_odBoxOk 5
      ⟨7333, 7365, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_30 :
    m8b_20a_odBoxOk 5
      ⟨7365, 7397, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_31 :
    m8b_20a_odBoxOk 5
      ⟨7397, 7429, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_32 :
    m8b_20a_odBoxOk 5
      ⟨7429, 7461, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_33 :
    m8b_20a_odBoxOk 5
      ⟨7461, 7493, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_34 :
    m8b_20a_odBoxOk 5
      ⟨7493, 7525, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_35 :
    m8b_20a_odBoxOk 5
      ⟨7525, 7557, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od5_g0_36 :
    m8b_20a_odBoxOk 5
      ⟨7557, 7605, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_20a_od5_g0_boxes : List OddFastBox :=
  [⟨6405, 6437, 1024, 42, 10, 1, true⟩, ⟨6437, 6469, 1024, 42, 10, 1, true⟩,
   ⟨6469, 6501, 1024, 42, 10, 1, true⟩, ⟨6501, 6533, 1024, 42, 11, 1, true⟩,
   ⟨6533, 6565, 1024, 42, 11, 1, true⟩, ⟨6565, 6597, 1024, 42, 11, 1, true⟩,
   ⟨6597, 6629, 1024, 42, 11, 1, true⟩, ⟨6629, 6661, 1024, 42, 12, 1, true⟩,
   ⟨6661, 6693, 1024, 42, 13, 1, false⟩, ⟨6693, 6725, 1024, 42, 13, 1, false⟩,
   ⟨6725, 6757, 1024, 42, 13, 1, false⟩, ⟨6757, 6789, 1024, 42, 13, 1, false⟩,
   ⟨6789, 6821, 1024, 42, 13, 1, false⟩, ⟨6821, 6853, 1024, 42, 13, 1, false⟩,
   ⟨6853, 6885, 1024, 42, 13, 1, false⟩, ⟨6885, 6917, 1024, 42, 12, 1, false⟩,
   ⟨6917, 6949, 1024, 42, 12, 1, false⟩, ⟨6949, 6981, 1024, 42, 12, 1, false⟩,
   ⟨6981, 7013, 1024, 42, 12, 1, false⟩, ⟨7013, 7045, 1024, 42, 12, 1, false⟩,
   ⟨7045, 7077, 1024, 42, 11, 1, false⟩, ⟨7077, 7109, 1024, 42, 11, 1, false⟩,
   ⟨7109, 7141, 1024, 42, 11, 1, false⟩, ⟨7141, 7173, 1024, 42, 11, 1, false⟩,
   ⟨7173, 7205, 1024, 41, 11, 1, false⟩, ⟨7205, 7237, 1024, 41, 10, 1, false⟩,
   ⟨7237, 7269, 1024, 41, 10, 1, false⟩, ⟨7269, 7301, 1024, 41, 10, 1, false⟩,
   ⟨7301, 7333, 1024, 41, 10, 1, false⟩, ⟨7333, 7365, 1024, 41, 10, 1, false⟩,
   ⟨7365, 7397, 1024, 41, 10, 1, false⟩, ⟨7397, 7429, 1024, 41, 10, 1, false⟩,
   ⟨7429, 7461, 1024, 41, 10, 1, false⟩, ⟨7461, 7493, 1024, 41, 10, 1, false⟩,
   ⟨7493, 7525, 1024, 41, 10, 1, false⟩, ⟨7525, 7557, 1024, 41, 9, 1, false⟩,
   ⟨7557, 7605, 1024, 41, 10, 1, false⟩]
private theorem m8b_20a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_20a_pPos m8b_20a_pNeg m8b_20a_pPosCol m8b_20a_pNegCol
      1032 1034 2600 2605 2000 5 48 1 7605 1024 6405 1024 m8b_20a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od5_g0_36 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_20a_od5_g0 :
    OnRect 1032 1034 2600 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_20a_alpha 48 1 5
        6405 1024 7605 1024) :=
  m8b_20a_gOddSeg 5 6405 1024 (by decide) 7605 1024 (by decide)
    m8b_20a_od5_g0_boxes rfl m8b_20a_od5_g0_ok

private theorem m8b_20a_od7_g0_0 :
    m8b_20a_odBoxOk 7
      ⟨4321, 4334, 512, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od7_g0_1 :
    m8b_20a_odBoxOk 7
      ⟨4334, 4347, 512, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od7_g0_2 :
    m8b_20a_odBoxOk 7
      ⟨4347, 4360, 512, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od7_g0_3 :
    m8b_20a_odBoxOk 7
      ⟨4360, 4373, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od7_g0_4 :
    m8b_20a_odBoxOk 7
      ⟨4373, 4386, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od7_g0_5 :
    m8b_20a_odBoxOk 7
      ⟨4386, 4399, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od7_g0_6 :
    m8b_20a_odBoxOk 7
      ⟨4399, 4412, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od7_g0_7 :
    m8b_20a_odBoxOk 7
      ⟨4412, 4425, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_20a_od7_g0_boxes : List OddFastBox :=
  [⟨4321, 4334, 512, 40, 10, 1, true⟩, ⟨4334, 4347, 512, 40, 10, 1, true⟩,
   ⟨4347, 4360, 512, 40, 10, 1, true⟩, ⟨4360, 4373, 512, 40, 11, 1, false⟩,
   ⟨4373, 4386, 512, 40, 11, 1, false⟩, ⟨4386, 4399, 512, 40, 10, 1, false⟩,
   ⟨4399, 4412, 512, 40, 10, 1, false⟩, ⟨4412, 4425, 512, 40, 10, 1, false⟩]
private theorem m8b_20a_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_20a_pPos m8b_20a_pNeg m8b_20a_pPosCol m8b_20a_pNegCol
      1032 1034 2600 2605 2000 7 48 1 4425 512 4321 512 m8b_20a_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od7_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od7_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od7_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od7_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20a_od7_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_20a_od7_g0 :
    OnRect 1032 1034 2600 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_20a_alpha 48 1 7
        4321 512 4425 512) :=
  m8b_20a_gOddSeg 7 4321 512 (by decide) 4425 512 (by decide)
    m8b_20a_od7_g0_boxes rfl m8b_20a_od7_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
