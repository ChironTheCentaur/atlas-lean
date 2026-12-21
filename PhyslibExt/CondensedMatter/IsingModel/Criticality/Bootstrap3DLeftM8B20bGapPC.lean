/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20bCore

/-!
# Tile-level gap boxes for `m8b_20b` (windows the parent `pcp043` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m8b_20b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m8b_20b_m11 m8b_20b_m12 m8b_20b_m22
      m8b_20b_m11Col m8b_20b_m12Col m8b_20b_m22Col
      m8b_20b_hsI m8b_20b_hσI m8b_20b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2605 2610 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_20b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_20b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m8b_20b_m11 m8b_20b_m12 m8b_20b_m22
    m8b_20b_m11Col m8b_20b_m12Col m8b_20b_m22Col
    (by decide) (by decide) (by decide) m8b_20b_mat_ok
    m8b_20b_m11Col_ok m8b_20b_m12Col_ok m8b_20b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m8b_20b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m8b_20b_pPos m8b_20b_pNeg
      m8b_20b_pPosCol m8b_20b_pNegCol
      1032 1034 2605 2610 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2605 2610 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_20b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m8b_20b_δ0I.Mem s35_scale
      (((2605 + 2610 - (1032 + 1034) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m8b_20b_hδI.Mem s35_scale
      (((2610 - 2605 + (1034 - 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_20b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_20b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m8b_20b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m8b_20b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_20b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m8b_20b_psi_ok
    m8b_20b_pPosCol_ok m8b_20b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m8b_20b_od0_g0_0 :
    m8b_20b_odBoxOk 0
      ⟨192, 195, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_20b_od0_g0_boxes : List OddFastBox :=
  [⟨192, 195, 64, 45, 10, 1, false⟩]
private theorem m8b_20b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_20b_pPos m8b_20b_pNeg m8b_20b_pPosCol m8b_20b_pNegCol
      1032 1034 2605 2610 2000 0 48 1 195 64 192 64 m8b_20b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_20b_od0_g0 :
    OnRect 1032 1034 2605 2610 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_20b_alpha 48 1 0
        192 64 195 64) :=
  m8b_20b_gOddSeg 0 192 64 (by decide) 195 64 (by decide)
    m8b_20b_od0_g0_boxes rfl m8b_20b_od0_g0_ok

private theorem m8b_20b_od1_g0_0 :
    m8b_20b_odBoxOk 1
      ⟨128, 129, 64, 46, 11, 1, true⟩ = true := by
  decide +kernel
private def m8b_20b_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 11, 1, true⟩]
private theorem m8b_20b_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_20b_pPos m8b_20b_pNeg m8b_20b_pPosCol m8b_20b_pNegCol
      1032 1034 2605 2610 2000 1 48 1 129 64 128 64 m8b_20b_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_20b_od1_g0 :
    OnRect 1032 1034 2605 2610 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_20b_alpha 48 1 1
        128 64 129 64) :=
  m8b_20b_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    m8b_20b_od1_g0_boxes rfl m8b_20b_od1_g0_ok

private theorem m8b_20b_od2_g0_0 :
    m8b_20b_odBoxOk 2
      ⟨1651, 1683, 512, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_1 :
    m8b_20b_odBoxOk 2
      ⟨1683, 1715, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_2 :
    m8b_20b_odBoxOk 2
      ⟨1715, 1747, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_3 :
    m8b_20b_odBoxOk 2
      ⟨1747, 1779, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_4 :
    m8b_20b_odBoxOk 2
      ⟨1779, 1811, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_5 :
    m8b_20b_odBoxOk 2
      ⟨1811, 1827, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_6 :
    m8b_20b_odBoxOk 2
      ⟨1827, 1843, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_7 :
    m8b_20b_odBoxOk 2
      ⟨1843, 1859, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_8 :
    m8b_20b_odBoxOk 2
      ⟨1859, 1875, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_9 :
    m8b_20b_odBoxOk 2
      ⟨1875, 1891, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_10 :
    m8b_20b_odBoxOk 2
      ⟨1891, 1907, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_11 :
    m8b_20b_odBoxOk 2
      ⟨1907, 1923, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_12 :
    m8b_20b_odBoxOk 2
      ⟨1923, 1939, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_13 :
    m8b_20b_odBoxOk 2
      ⟨1939, 1955, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_14 :
    m8b_20b_odBoxOk 2
      ⟨1955, 1971, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_15 :
    m8b_20b_odBoxOk 2
      ⟨1971, 1987, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_16 :
    m8b_20b_odBoxOk 2
      ⟨1987, 2003, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_17 :
    m8b_20b_odBoxOk 2
      ⟨2003, 2019, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_18 :
    m8b_20b_odBoxOk 2
      ⟨2019, 2035, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_19 :
    m8b_20b_odBoxOk 2
      ⟨2035, 2051, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_20 :
    m8b_20b_odBoxOk 2
      ⟨2051, 2067, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_21 :
    m8b_20b_odBoxOk 2
      ⟨2067, 2083, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_22 :
    m8b_20b_odBoxOk 2
      ⟨2083, 2099, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_23 :
    m8b_20b_odBoxOk 2
      ⟨2099, 2115, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_24 :
    m8b_20b_odBoxOk 2
      ⟨2115, 2131, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_25 :
    m8b_20b_odBoxOk 2
      ⟨2131, 2147, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_26 :
    m8b_20b_odBoxOk 2
      ⟨2147, 2163, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_27 :
    m8b_20b_odBoxOk 2
      ⟨2163, 2179, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_28 :
    m8b_20b_odBoxOk 2
      ⟨2179, 2195, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_29 :
    m8b_20b_odBoxOk 2
      ⟨2195, 2211, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_30 :
    m8b_20b_odBoxOk 2
      ⟨2211, 2227, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_31 :
    m8b_20b_odBoxOk 2
      ⟨2227, 2243, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_32 :
    m8b_20b_odBoxOk 2
      ⟨2243, 2259, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_33 :
    m8b_20b_odBoxOk 2
      ⟨2259, 2275, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_34 :
    m8b_20b_odBoxOk 2
      ⟨2275, 2291, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_35 :
    m8b_20b_odBoxOk 2
      ⟨2291, 2307, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_36 :
    m8b_20b_odBoxOk 2
      ⟨2307, 2323, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_37 :
    m8b_20b_odBoxOk 2
      ⟨2323, 2339, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_38 :
    m8b_20b_odBoxOk 2
      ⟨2339, 2355, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_39 :
    m8b_20b_odBoxOk 2
      ⟨2355, 2371, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_40 :
    m8b_20b_odBoxOk 2
      ⟨2371, 2387, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_41 :
    m8b_20b_odBoxOk 2
      ⟨2387, 2403, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_42 :
    m8b_20b_odBoxOk 2
      ⟨2403, 2419, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_43 :
    m8b_20b_odBoxOk 2
      ⟨2419, 2435, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_44 :
    m8b_20b_odBoxOk 2
      ⟨2435, 2451, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_45 :
    m8b_20b_odBoxOk 2
      ⟨2451, 2467, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_46 :
    m8b_20b_odBoxOk 2
      ⟨2467, 2483, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_47 :
    m8b_20b_odBoxOk 2
      ⟨2483, 2499, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_48 :
    m8b_20b_odBoxOk 2
      ⟨2499, 2515, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_49 :
    m8b_20b_odBoxOk 2
      ⟨2515, 2531, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_50 :
    m8b_20b_odBoxOk 2
      ⟨2531, 2547, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_51 :
    m8b_20b_odBoxOk 2
      ⟨2547, 2563, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_52 :
    m8b_20b_odBoxOk 2
      ⟨2563, 2579, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_53 :
    m8b_20b_odBoxOk 2
      ⟨2579, 2595, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_54 :
    m8b_20b_odBoxOk 2
      ⟨2595, 2611, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_55 :
    m8b_20b_odBoxOk 2
      ⟨2611, 2627, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_56 :
    m8b_20b_odBoxOk 2
      ⟨2627, 2643, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_57 :
    m8b_20b_odBoxOk 2
      ⟨2643, 2659, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_58 :
    m8b_20b_odBoxOk 2
      ⟨2659, 2675, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_59 :
    m8b_20b_odBoxOk 2
      ⟨2675, 2691, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_60 :
    m8b_20b_odBoxOk 2
      ⟨2691, 2723, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_61 :
    m8b_20b_odBoxOk 2
      ⟨2723, 2755, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_62 :
    m8b_20b_odBoxOk 2
      ⟨2755, 2783, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od2_g0_63 :
    m8b_20b_odBoxOk 2
      ⟨2783, 2811, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_20b_od2_g0_boxes : List OddFastBox :=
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
   ⟨2467, 2483, 512, 44, 11, 1, false⟩, ⟨2483, 2499, 512, 44, 10, 1, false⟩,
   ⟨2499, 2515, 512, 44, 10, 1, false⟩, ⟨2515, 2531, 512, 44, 10, 1, false⟩,
   ⟨2531, 2547, 512, 44, 10, 1, false⟩, ⟨2547, 2563, 512, 44, 10, 1, false⟩,
   ⟨2563, 2579, 512, 43, 10, 1, false⟩, ⟨2579, 2595, 512, 43, 10, 1, false⟩,
   ⟨2595, 2611, 512, 43, 10, 1, false⟩, ⟨2611, 2627, 512, 43, 10, 1, false⟩,
   ⟨2627, 2643, 512, 43, 10, 1, false⟩, ⟨2643, 2659, 512, 43, 9, 1, false⟩,
   ⟨2659, 2675, 512, 43, 9, 1, false⟩, ⟨2675, 2691, 512, 43, 9, 1, false⟩,
   ⟨2691, 2723, 512, 43, 13, 1, false⟩, ⟨2723, 2755, 512, 43, 12, 1, false⟩,
   ⟨2755, 2783, 512, 43, 11, 1, false⟩, ⟨2783, 2811, 512, 43, 10, 1, false⟩]
private theorem m8b_20b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_20b_pPos m8b_20b_pNeg m8b_20b_pPosCol m8b_20b_pNegCol
      1032 1034 2605 2610 2000 2 48 1 2811 512 1651 512 m8b_20b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od2_g0_63 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_20b_od2_g0 :
    OnRect 1032 1034 2605 2610 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_20b_alpha 48 1 2
        1651 512 2811 512) :=
  m8b_20b_gOddSeg 2 1651 512 (by decide) 2811 512 (by decide)
    m8b_20b_od2_g0_boxes rfl m8b_20b_od2_g0_ok

private theorem m8b_20b_od3_g0_0 :
    m8b_20b_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_1 :
    m8b_20b_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_2 :
    m8b_20b_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_3 :
    m8b_20b_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_4 :
    m8b_20b_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_5 :
    m8b_20b_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_6 :
    m8b_20b_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_7 :
    m8b_20b_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_8 :
    m8b_20b_odBoxOk 3
      ⟨272, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_9 :
    m8b_20b_odBoxOk 3
      ⟨273, 274, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_10 :
    m8b_20b_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_11 :
    m8b_20b_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_12 :
    m8b_20b_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_13 :
    m8b_20b_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_14 :
    m8b_20b_odBoxOk 3
      ⟨278, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_15 :
    m8b_20b_odBoxOk 3
      ⟨279, 280, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_16 :
    m8b_20b_odBoxOk 3
      ⟨280, 281, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_17 :
    m8b_20b_odBoxOk 3
      ⟨281, 282, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_18 :
    m8b_20b_odBoxOk 3
      ⟨282, 283, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_19 :
    m8b_20b_odBoxOk 3
      ⟨566, 567, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_20 :
    m8b_20b_odBoxOk 3
      ⟨567, 568, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_21 :
    m8b_20b_odBoxOk 3
      ⟨568, 569, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_22 :
    m8b_20b_odBoxOk 3
      ⟨569, 570, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_23 :
    m8b_20b_odBoxOk 3
      ⟨570, 571, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_24 :
    m8b_20b_odBoxOk 3
      ⟨571, 572, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_25 :
    m8b_20b_odBoxOk 3
      ⟨572, 573, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_26 :
    m8b_20b_odBoxOk 3
      ⟨573, 574, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_27 :
    m8b_20b_odBoxOk 3
      ⟨574, 575, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_28 :
    m8b_20b_odBoxOk 3
      ⟨575, 576, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_29 :
    m8b_20b_odBoxOk 3
      ⟨576, 577, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_30 :
    m8b_20b_odBoxOk 3
      ⟨577, 578, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_31 :
    m8b_20b_odBoxOk 3
      ⟨578, 579, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_32 :
    m8b_20b_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_33 :
    m8b_20b_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_34 :
    m8b_20b_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_35 :
    m8b_20b_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_36 :
    m8b_20b_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_37 :
    m8b_20b_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_38 :
    m8b_20b_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_39 :
    m8b_20b_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_40 :
    m8b_20b_odBoxOk 3
      ⟨587, 589, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_41 :
    m8b_20b_odBoxOk 3
      ⟨589, 591, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_42 :
    m8b_20b_odBoxOk 3
      ⟨591, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_43 :
    m8b_20b_odBoxOk 3
      ⟨593, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_44 :
    m8b_20b_odBoxOk 3
      ⟨595, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_45 :
    m8b_20b_odBoxOk 3
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_46 :
    m8b_20b_odBoxOk 3
      ⟨599, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_47 :
    m8b_20b_odBoxOk 3
      ⟨601, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_48 :
    m8b_20b_odBoxOk 3
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_49 :
    m8b_20b_odBoxOk 3
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_50 :
    m8b_20b_odBoxOk 3
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_51 :
    m8b_20b_odBoxOk 3
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_52 :
    m8b_20b_odBoxOk 3
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_53 :
    m8b_20b_odBoxOk 3
      ⟨613, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_54 :
    m8b_20b_odBoxOk 3
      ⟨615, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_55 :
    m8b_20b_odBoxOk 3
      ⟨617, 621, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_56 :
    m8b_20b_odBoxOk 3
      ⟨621, 625, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_57 :
    m8b_20b_odBoxOk 3
      ⟨625, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_58 :
    m8b_20b_odBoxOk 3
      ⟨629, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_59 :
    m8b_20b_odBoxOk 3
      ⟨633, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_60 :
    m8b_20b_odBoxOk 3
      ⟨637, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_61 :
    m8b_20b_odBoxOk 3
      ⟨641, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_62 :
    m8b_20b_odBoxOk 3
      ⟨645, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_63 :
    m8b_20b_odBoxOk 3
      ⟨649, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_64 :
    m8b_20b_odBoxOk 3
      ⟨653, 657, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_65 :
    m8b_20b_odBoxOk 3
      ⟨657, 661, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_66 :
    m8b_20b_odBoxOk 3
      ⟨661, 665, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_67 :
    m8b_20b_odBoxOk 3
      ⟨665, 669, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_68 :
    m8b_20b_odBoxOk 3
      ⟨669, 673, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_69 :
    m8b_20b_odBoxOk 3
      ⟨673, 677, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_70 :
    m8b_20b_odBoxOk 3
      ⟨677, 681, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_71 :
    m8b_20b_odBoxOk 3
      ⟨681, 685, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_72 :
    m8b_20b_odBoxOk 3
      ⟨685, 689, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_73 :
    m8b_20b_odBoxOk 3
      ⟨689, 693, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_74 :
    m8b_20b_odBoxOk 3
      ⟨693, 701, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_75 :
    m8b_20b_odBoxOk 3
      ⟨701, 709, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_76 :
    m8b_20b_odBoxOk 3
      ⟨709, 717, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_77 :
    m8b_20b_odBoxOk 3
      ⟨717, 725, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_78 :
    m8b_20b_odBoxOk 3
      ⟨1450, 1463, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od3_g0_79 :
    m8b_20b_odBoxOk 3
      ⟨1463, 1476, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_20b_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 12, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 14, 1, true⟩, ⟨135, 136, 32, 44, 14, 1, true⟩,
   ⟨272, 273, 64, 44, 13, 1, true⟩, ⟨273, 274, 64, 44, 13, 1, true⟩,
   ⟨274, 275, 64, 44, 13, 1, true⟩, ⟨275, 276, 64, 44, 13, 1, true⟩,
   ⟨276, 277, 64, 44, 14, 1, true⟩, ⟨277, 278, 64, 44, 14, 1, true⟩,
   ⟨278, 279, 64, 44, 14, 1, true⟩, ⟨279, 280, 64, 44, 15, 1, true⟩,
   ⟨280, 281, 64, 44, 15, 1, true⟩, ⟨281, 282, 64, 44, 15, 4, true⟩,
   ⟨282, 283, 64, 44, 16, 4, true⟩, ⟨566, 567, 128, 44, 15, 1, true⟩,
   ⟨567, 568, 128, 44, 15, 1, true⟩, ⟨568, 569, 128, 44, 15, 1, true⟩,
   ⟨569, 570, 128, 44, 15, 1, true⟩, ⟨570, 571, 128, 44, 15, 1, true⟩,
   ⟨571, 572, 128, 44, 15, 1, true⟩, ⟨572, 573, 128, 44, 15, 1, true⟩,
   ⟨573, 574, 128, 44, 15, 1, true⟩, ⟨574, 575, 128, 44, 15, 1, true⟩,
   ⟨575, 576, 128, 44, 15, 1, true⟩, ⟨576, 577, 128, 44, 15, 1, false⟩,
   ⟨577, 578, 128, 44, 15, 1, false⟩, ⟨578, 579, 128, 44, 15, 1, false⟩,
   ⟨579, 580, 128, 44, 14, 1, false⟩, ⟨580, 581, 128, 44, 14, 1, false⟩,
   ⟨581, 582, 128, 44, 14, 1, false⟩, ⟨582, 583, 128, 44, 14, 1, false⟩,
   ⟨583, 584, 128, 44, 14, 1, false⟩, ⟨584, 585, 128, 44, 14, 1, false⟩,
   ⟨585, 586, 128, 44, 14, 1, false⟩, ⟨586, 587, 128, 44, 14, 1, false⟩,
   ⟨587, 589, 128, 44, 17, 1, false⟩, ⟨589, 591, 128, 44, 15, 1, false⟩,
   ⟨591, 593, 128, 44, 14, 1, false⟩, ⟨593, 595, 128, 44, 14, 1, false⟩,
   ⟨595, 597, 128, 44, 14, 1, false⟩, ⟨597, 599, 128, 44, 13, 1, false⟩,
   ⟨599, 601, 128, 44, 13, 1, false⟩, ⟨601, 603, 128, 44, 13, 1, false⟩,
   ⟨603, 605, 128, 44, 12, 1, false⟩, ⟨605, 607, 128, 44, 12, 1, false⟩,
   ⟨607, 609, 128, 44, 12, 1, false⟩, ⟨609, 611, 128, 44, 12, 1, false⟩,
   ⟨611, 613, 128, 44, 12, 1, false⟩, ⟨613, 615, 128, 44, 12, 1, false⟩,
   ⟨615, 617, 128, 44, 12, 1, false⟩, ⟨617, 621, 128, 44, 15, 1, false⟩,
   ⟨621, 625, 128, 44, 14, 1, false⟩, ⟨625, 629, 128, 44, 13, 1, false⟩,
   ⟨629, 633, 128, 44, 12, 1, false⟩, ⟨633, 637, 128, 44, 12, 1, false⟩,
   ⟨637, 641, 128, 44, 12, 1, false⟩, ⟨641, 645, 128, 43, 12, 1, false⟩,
   ⟨645, 649, 128, 43, 12, 1, false⟩, ⟨649, 653, 128, 43, 12, 1, false⟩,
   ⟨653, 657, 128, 43, 11, 1, false⟩, ⟨657, 661, 128, 43, 11, 1, false⟩,
   ⟨661, 665, 128, 43, 11, 1, false⟩, ⟨665, 669, 128, 43, 11, 1, false⟩,
   ⟨669, 673, 128, 43, 11, 1, false⟩, ⟨673, 677, 128, 43, 10, 1, false⟩,
   ⟨677, 681, 128, 43, 10, 1, false⟩, ⟨681, 685, 128, 43, 10, 1, false⟩,
   ⟨685, 689, 128, 43, 10, 1, false⟩, ⟨689, 693, 128, 43, 10, 1, false⟩,
   ⟨693, 701, 128, 43, 12, 1, false⟩, ⟨701, 709, 128, 43, 12, 1, false⟩,
   ⟨709, 717, 128, 43, 11, 1, false⟩, ⟨717, 725, 128, 43, 10, 1, false⟩,
   ⟨1450, 1463, 256, 43, 10, 1, false⟩, ⟨1463, 1476, 256, 43, 10, 1, false⟩]
private theorem m8b_20b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_20b_pPos m8b_20b_pNeg m8b_20b_pPosCol m8b_20b_pNegCol
      1032 1034 2605 2610 2000 3 48 1 1476 256 128 32 m8b_20b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od3_g0_79 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_20b_od3_g0 :
    OnRect 1032 1034 2605 2610 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_20b_alpha 48 1 3
        128 32 1476 256) :=
  m8b_20b_gOddSeg 3 128 32 (by decide) 1476 256 (by decide)
    m8b_20b_od3_g0_boxes rfl m8b_20b_od3_g0_ok

private theorem m8b_20b_od4_g0_0 :
    m8b_20b_odBoxOk 4
      ⟨2937, 2958, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_1 :
    m8b_20b_odBoxOk 4
      ⟨2958, 2979, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_2 :
    m8b_20b_odBoxOk 4
      ⟨2979, 3000, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_3 :
    m8b_20b_odBoxOk 4
      ⟨6000, 6021, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_4 :
    m8b_20b_odBoxOk 4
      ⟨6021, 6042, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_5 :
    m8b_20b_odBoxOk 4
      ⟨6042, 6063, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_6 :
    m8b_20b_odBoxOk 4
      ⟨6063, 6084, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_7 :
    m8b_20b_odBoxOk 4
      ⟨6084, 6105, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_8 :
    m8b_20b_odBoxOk 4
      ⟨6105, 6126, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_9 :
    m8b_20b_odBoxOk 4
      ⟨6126, 6147, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_10 :
    m8b_20b_odBoxOk 4
      ⟨6147, 6168, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_11 :
    m8b_20b_odBoxOk 4
      ⟨6168, 6189, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_12 :
    m8b_20b_odBoxOk 4
      ⟨6189, 6210, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_13 :
    m8b_20b_odBoxOk 4
      ⟨6210, 6231, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_14 :
    m8b_20b_odBoxOk 4
      ⟨6231, 6252, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_15 :
    m8b_20b_odBoxOk 4
      ⟨6252, 6273, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_16 :
    m8b_20b_odBoxOk 4
      ⟨6273, 6294, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_17 :
    m8b_20b_odBoxOk 4
      ⟨6294, 6315, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_18 :
    m8b_20b_odBoxOk 4
      ⟨6315, 6336, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_19 :
    m8b_20b_odBoxOk 4
      ⟨6336, 6357, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_20 :
    m8b_20b_odBoxOk 4
      ⟨6357, 6378, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_21 :
    m8b_20b_odBoxOk 4
      ⟨6378, 6399, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_22 :
    m8b_20b_odBoxOk 4
      ⟨6399, 6420, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_23 :
    m8b_20b_odBoxOk 4
      ⟨6420, 6441, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_24 :
    m8b_20b_odBoxOk 4
      ⟨6441, 6483, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_25 :
    m8b_20b_odBoxOk 4
      ⟨12966, 13029, 2048, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od4_g0_26 :
    m8b_20b_odBoxOk 4
      ⟨13029, 13092, 2048, 42, 9, 1, false⟩ = true := by
  decide +kernel
private def m8b_20b_od4_g0_boxes : List OddFastBox :=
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
   ⟨6357, 6378, 1024, 42, 11, 1, false⟩, ⟨6378, 6399, 1024, 42, 10, 1, false⟩,
   ⟨6399, 6420, 1024, 42, 10, 1, false⟩, ⟨6420, 6441, 1024, 42, 9, 1, false⟩,
   ⟨6441, 6483, 1024, 42, 12, 1, false⟩, ⟨12966, 13029, 2048, 42, 9, 1, false⟩,
   ⟨13029, 13092, 2048, 42, 9, 1, false⟩]
private theorem m8b_20b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_20b_pPos m8b_20b_pNeg m8b_20b_pPosCol m8b_20b_pNegCol
      1032 1034 2605 2610 2000 4 48 1 13092 2048 2937 512 m8b_20b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od4_g0_26 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_20b_od4_g0 :
    OnRect 1032 1034 2605 2610 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_20b_alpha 48 1 4
        2937 512 13092 2048) :=
  m8b_20b_gOddSeg 4 2937 512 (by decide) 13092 2048 (by decide)
    m8b_20b_od4_g0_boxes rfl m8b_20b_od4_g0_ok

private theorem m8b_20b_od5_g0_0 :
    m8b_20b_odBoxOk 5
      ⟨6405, 6437, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_1 :
    m8b_20b_odBoxOk 5
      ⟨6437, 6469, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_2 :
    m8b_20b_odBoxOk 5
      ⟨6469, 6501, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_3 :
    m8b_20b_odBoxOk 5
      ⟨6501, 6533, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_4 :
    m8b_20b_odBoxOk 5
      ⟨6533, 6565, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_5 :
    m8b_20b_odBoxOk 5
      ⟨6565, 6597, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_6 :
    m8b_20b_odBoxOk 5
      ⟨6597, 6629, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_7 :
    m8b_20b_odBoxOk 5
      ⟨6629, 6661, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_8 :
    m8b_20b_odBoxOk 5
      ⟨6661, 6693, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_9 :
    m8b_20b_odBoxOk 5
      ⟨6693, 6725, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_10 :
    m8b_20b_odBoxOk 5
      ⟨6725, 6757, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_11 :
    m8b_20b_odBoxOk 5
      ⟨6757, 6789, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_12 :
    m8b_20b_odBoxOk 5
      ⟨6789, 6821, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_13 :
    m8b_20b_odBoxOk 5
      ⟨6821, 6853, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_14 :
    m8b_20b_odBoxOk 5
      ⟨6853, 6885, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_15 :
    m8b_20b_odBoxOk 5
      ⟨6885, 6917, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_16 :
    m8b_20b_odBoxOk 5
      ⟨6917, 6949, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_17 :
    m8b_20b_odBoxOk 5
      ⟨6949, 6981, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_18 :
    m8b_20b_odBoxOk 5
      ⟨6981, 7013, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_19 :
    m8b_20b_odBoxOk 5
      ⟨7013, 7045, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_20 :
    m8b_20b_odBoxOk 5
      ⟨7045, 7077, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_21 :
    m8b_20b_odBoxOk 5
      ⟨7077, 7109, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_22 :
    m8b_20b_odBoxOk 5
      ⟨7109, 7141, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_23 :
    m8b_20b_odBoxOk 5
      ⟨7141, 7173, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_24 :
    m8b_20b_odBoxOk 5
      ⟨7173, 7205, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_25 :
    m8b_20b_odBoxOk 5
      ⟨7205, 7237, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_26 :
    m8b_20b_odBoxOk 5
      ⟨7237, 7269, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_27 :
    m8b_20b_odBoxOk 5
      ⟨7269, 7301, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_28 :
    m8b_20b_odBoxOk 5
      ⟨7301, 7333, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_29 :
    m8b_20b_odBoxOk 5
      ⟨7333, 7365, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_30 :
    m8b_20b_odBoxOk 5
      ⟨7365, 7397, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_31 :
    m8b_20b_odBoxOk 5
      ⟨7397, 7429, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_32 :
    m8b_20b_odBoxOk 5
      ⟨7429, 7461, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_33 :
    m8b_20b_odBoxOk 5
      ⟨7461, 7493, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_34 :
    m8b_20b_odBoxOk 5
      ⟨7493, 7525, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_35 :
    m8b_20b_odBoxOk 5
      ⟨7525, 7557, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od5_g0_36 :
    m8b_20b_odBoxOk 5
      ⟨7557, 7605, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_20b_od5_g0_boxes : List OddFastBox :=
  [⟨6405, 6437, 1024, 42, 10, 1, true⟩, ⟨6437, 6469, 1024, 42, 10, 1, true⟩,
   ⟨6469, 6501, 1024, 42, 10, 1, true⟩, ⟨6501, 6533, 1024, 42, 11, 1, true⟩,
   ⟨6533, 6565, 1024, 42, 11, 1, true⟩, ⟨6565, 6597, 1024, 42, 11, 1, true⟩,
   ⟨6597, 6629, 1024, 42, 11, 1, true⟩, ⟨6629, 6661, 1024, 42, 12, 1, true⟩,
   ⟨6661, 6693, 1024, 42, 12, 1, false⟩, ⟨6693, 6725, 1024, 42, 12, 1, false⟩,
   ⟨6725, 6757, 1024, 42, 12, 1, false⟩, ⟨6757, 6789, 1024, 42, 12, 1, false⟩,
   ⟨6789, 6821, 1024, 42, 12, 1, false⟩, ⟨6821, 6853, 1024, 42, 12, 1, false⟩,
   ⟨6853, 6885, 1024, 42, 12, 1, false⟩, ⟨6885, 6917, 1024, 42, 12, 1, false⟩,
   ⟨6917, 6949, 1024, 42, 12, 1, false⟩, ⟨6949, 6981, 1024, 42, 12, 1, false⟩,
   ⟨6981, 7013, 1024, 42, 12, 1, false⟩, ⟨7013, 7045, 1024, 42, 11, 1, false⟩,
   ⟨7045, 7077, 1024, 42, 11, 1, false⟩, ⟨7077, 7109, 1024, 42, 11, 1, false⟩,
   ⟨7109, 7141, 1024, 42, 11, 1, false⟩, ⟨7141, 7173, 1024, 42, 11, 1, false⟩,
   ⟨7173, 7205, 1024, 41, 11, 1, false⟩, ⟨7205, 7237, 1024, 41, 10, 1, false⟩,
   ⟨7237, 7269, 1024, 41, 10, 1, false⟩, ⟨7269, 7301, 1024, 41, 10, 1, false⟩,
   ⟨7301, 7333, 1024, 41, 10, 1, false⟩, ⟨7333, 7365, 1024, 41, 10, 1, false⟩,
   ⟨7365, 7397, 1024, 41, 10, 1, false⟩, ⟨7397, 7429, 1024, 41, 10, 1, false⟩,
   ⟨7429, 7461, 1024, 41, 10, 1, false⟩, ⟨7461, 7493, 1024, 41, 10, 1, false⟩,
   ⟨7493, 7525, 1024, 41, 10, 1, false⟩, ⟨7525, 7557, 1024, 41, 9, 1, false⟩,
   ⟨7557, 7605, 1024, 41, 10, 1, false⟩]
private theorem m8b_20b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_20b_pPos m8b_20b_pNeg m8b_20b_pPosCol m8b_20b_pNegCol
      1032 1034 2605 2610 2000 5 48 1 7605 1024 6405 1024 m8b_20b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od5_g0_36 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_20b_od5_g0 :
    OnRect 1032 1034 2605 2610 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_20b_alpha 48 1 5
        6405 1024 7605 1024) :=
  m8b_20b_gOddSeg 5 6405 1024 (by decide) 7605 1024 (by decide)
    m8b_20b_od5_g0_boxes rfl m8b_20b_od5_g0_ok

private theorem m8b_20b_od7_g0_0 :
    m8b_20b_odBoxOk 7
      ⟨4321, 4334, 512, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od7_g0_1 :
    m8b_20b_odBoxOk 7
      ⟨4334, 4347, 512, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od7_g0_2 :
    m8b_20b_odBoxOk 7
      ⟨4347, 4360, 512, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20b_od7_g0_3 :
    m8b_20b_odBoxOk 7
      ⟨4360, 4373, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od7_g0_4 :
    m8b_20b_odBoxOk 7
      ⟨4373, 4386, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od7_g0_5 :
    m8b_20b_odBoxOk 7
      ⟨4386, 4399, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od7_g0_6 :
    m8b_20b_odBoxOk 7
      ⟨4399, 4412, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20b_od7_g0_7 :
    m8b_20b_odBoxOk 7
      ⟨4412, 4425, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_20b_od7_g0_boxes : List OddFastBox :=
  [⟨4321, 4334, 512, 40, 10, 1, true⟩, ⟨4334, 4347, 512, 40, 10, 1, true⟩,
   ⟨4347, 4360, 512, 40, 10, 1, true⟩, ⟨4360, 4373, 512, 40, 10, 1, false⟩,
   ⟨4373, 4386, 512, 40, 10, 1, false⟩, ⟨4386, 4399, 512, 40, 10, 1, false⟩,
   ⟨4399, 4412, 512, 40, 10, 1, false⟩, ⟨4412, 4425, 512, 40, 10, 1, false⟩]
private theorem m8b_20b_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_20b_pPos m8b_20b_pNeg m8b_20b_pPosCol m8b_20b_pNegCol
      1032 1034 2605 2610 2000 7 48 1 4425 512 4321 512 m8b_20b_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od7_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od7_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od7_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od7_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_20b_od7_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_20b_od7_g0 :
    OnRect 1032 1034 2605 2610 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_20b_alpha 48 1 7
        4321 512 4425 512) :=
  m8b_20b_gOddSeg 7 4321 512 (by decide) 4425 512 (by decide)
    m8b_20b_od7_g0_boxes rfl m8b_20b_od7_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
