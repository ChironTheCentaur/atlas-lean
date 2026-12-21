/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B09aCore

/-!
# Tile-level gap boxes for `m5b_09a` (windows the parent `pcp077` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m5b_09a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m5b_09a_m11 m5b_09a_m12 m5b_09a_m22
      m5b_09a_m11Col m5b_09a_m12Col m5b_09a_m22Col
      m5b_09a_hsI m5b_09a_hσI m5b_09a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1018 1021 2570 2575 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_09a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_09a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m5b_09a_m11 m5b_09a_m12 m5b_09a_m22
    m5b_09a_m11Col m5b_09a_m12Col m5b_09a_m22Col
    (by decide) (by decide) (by decide) m5b_09a_mat_ok
    m5b_09a_m11Col_ok m5b_09a_m12Col_ok m5b_09a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m5b_09a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m5b_09a_pPos m5b_09a_pNeg
      m5b_09a_pPosCol m5b_09a_pNegCol
      1018 1021 2570 2575 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1018 1021 2570 2575 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_09a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m5b_09a_δ0I.Mem s35_scale
      (((2570 + 2575 - (1018 + 1021) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m5b_09a_hδI.Mem s35_scale
      (((2575 - 2570 + (1021 - 1018) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_09a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_09a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m5b_09a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m5b_09a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_09a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m5b_09a_psi_ok
    m5b_09a_pPosCol_ok m5b_09a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m5b_09a_od2_g0_0 :
    m5b_09a_odBoxOk 2
      ⟨1729, 1761, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_1 :
    m5b_09a_odBoxOk 2
      ⟨1761, 1793, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_2 :
    m5b_09a_odBoxOk 2
      ⟨1793, 1809, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_3 :
    m5b_09a_odBoxOk 2
      ⟨1809, 1825, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_4 :
    m5b_09a_odBoxOk 2
      ⟨1825, 1841, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_5 :
    m5b_09a_odBoxOk 2
      ⟨1841, 1857, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_6 :
    m5b_09a_odBoxOk 2
      ⟨1857, 1873, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_7 :
    m5b_09a_odBoxOk 2
      ⟨1873, 1889, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_8 :
    m5b_09a_odBoxOk 2
      ⟨1889, 1905, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_9 :
    m5b_09a_odBoxOk 2
      ⟨1905, 1921, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_10 :
    m5b_09a_odBoxOk 2
      ⟨1921, 1937, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_11 :
    m5b_09a_odBoxOk 2
      ⟨1937, 1953, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_12 :
    m5b_09a_odBoxOk 2
      ⟨1953, 1969, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_13 :
    m5b_09a_odBoxOk 2
      ⟨1969, 1985, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_14 :
    m5b_09a_odBoxOk 2
      ⟨1985, 2001, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_15 :
    m5b_09a_odBoxOk 2
      ⟨2001, 2017, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_16 :
    m5b_09a_odBoxOk 2
      ⟨2017, 2033, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_17 :
    m5b_09a_odBoxOk 2
      ⟨2033, 2049, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_18 :
    m5b_09a_odBoxOk 2
      ⟨2049, 2065, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_19 :
    m5b_09a_odBoxOk 2
      ⟨2065, 2081, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_20 :
    m5b_09a_odBoxOk 2
      ⟨2081, 2097, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_21 :
    m5b_09a_odBoxOk 2
      ⟨2097, 2113, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_22 :
    m5b_09a_odBoxOk 2
      ⟨2113, 2129, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_23 :
    m5b_09a_odBoxOk 2
      ⟨2129, 2145, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_24 :
    m5b_09a_odBoxOk 2
      ⟨2145, 2161, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_25 :
    m5b_09a_odBoxOk 2
      ⟨2161, 2177, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_26 :
    m5b_09a_odBoxOk 2
      ⟨2177, 2193, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_27 :
    m5b_09a_odBoxOk 2
      ⟨2193, 2209, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_28 :
    m5b_09a_odBoxOk 2
      ⟨2209, 2225, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_29 :
    m5b_09a_odBoxOk 2
      ⟨2225, 2241, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_30 :
    m5b_09a_odBoxOk 2
      ⟨2241, 2257, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_31 :
    m5b_09a_odBoxOk 2
      ⟨2257, 2273, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_32 :
    m5b_09a_odBoxOk 2
      ⟨2273, 2289, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_33 :
    m5b_09a_odBoxOk 2
      ⟨2289, 2305, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_34 :
    m5b_09a_odBoxOk 2
      ⟨2305, 2321, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_35 :
    m5b_09a_odBoxOk 2
      ⟨2321, 2337, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_36 :
    m5b_09a_odBoxOk 2
      ⟨2337, 2353, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_37 :
    m5b_09a_odBoxOk 2
      ⟨2353, 2369, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_38 :
    m5b_09a_odBoxOk 2
      ⟨2369, 2385, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_39 :
    m5b_09a_odBoxOk 2
      ⟨2385, 2401, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_40 :
    m5b_09a_odBoxOk 2
      ⟨2401, 2417, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_41 :
    m5b_09a_odBoxOk 2
      ⟨2417, 2433, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_42 :
    m5b_09a_odBoxOk 2
      ⟨2433, 2449, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_43 :
    m5b_09a_odBoxOk 2
      ⟨2449, 2465, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od2_g0_44 :
    m5b_09a_odBoxOk 2
      ⟨2465, 2497, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m5b_09a_od2_g0_boxes : List OddFastBox :=
  [⟨1729, 1761, 512, 45, 12, 1, true⟩, ⟨1761, 1793, 512, 45, 12, 1, true⟩,
   ⟨1793, 1809, 512, 45, 11, 1, false⟩, ⟨1809, 1825, 512, 45, 11, 1, false⟩,
   ⟨1825, 1841, 512, 45, 11, 1, false⟩, ⟨1841, 1857, 512, 45, 11, 1, false⟩,
   ⟨1857, 1873, 512, 45, 11, 1, false⟩, ⟨1873, 1889, 512, 45, 11, 1, false⟩,
   ⟨1889, 1905, 512, 45, 11, 1, false⟩, ⟨1905, 1921, 512, 45, 11, 1, false⟩,
   ⟨1921, 1937, 512, 45, 11, 1, false⟩, ⟨1937, 1953, 512, 45, 11, 1, false⟩,
   ⟨1953, 1969, 512, 45, 11, 1, false⟩, ⟨1969, 1985, 512, 45, 11, 1, false⟩,
   ⟨1985, 2001, 512, 45, 11, 1, false⟩, ⟨2001, 2017, 512, 45, 11, 1, false⟩,
   ⟨2017, 2033, 512, 45, 11, 1, false⟩, ⟨2033, 2049, 512, 45, 11, 1, false⟩,
   ⟨2049, 2065, 512, 44, 11, 1, false⟩, ⟨2065, 2081, 512, 44, 11, 1, false⟩,
   ⟨2081, 2097, 512, 44, 11, 1, false⟩, ⟨2097, 2113, 512, 44, 11, 1, false⟩,
   ⟨2113, 2129, 512, 44, 11, 1, false⟩, ⟨2129, 2145, 512, 44, 11, 1, false⟩,
   ⟨2145, 2161, 512, 44, 11, 1, false⟩, ⟨2161, 2177, 512, 44, 11, 1, false⟩,
   ⟨2177, 2193, 512, 44, 12, 1, false⟩, ⟨2193, 2209, 512, 44, 12, 1, false⟩,
   ⟨2209, 2225, 512, 44, 12, 1, false⟩, ⟨2225, 2241, 512, 44, 12, 1, false⟩,
   ⟨2241, 2257, 512, 44, 12, 1, false⟩, ⟨2257, 2273, 512, 44, 12, 1, false⟩,
   ⟨2273, 2289, 512, 44, 12, 1, false⟩, ⟨2289, 2305, 512, 44, 12, 1, false⟩,
   ⟨2305, 2321, 512, 44, 12, 1, false⟩, ⟨2321, 2337, 512, 44, 12, 1, false⟩,
   ⟨2337, 2353, 512, 44, 12, 1, false⟩, ⟨2353, 2369, 512, 44, 11, 1, false⟩,
   ⟨2369, 2385, 512, 44, 11, 1, false⟩, ⟨2385, 2401, 512, 44, 11, 1, false⟩,
   ⟨2401, 2417, 512, 44, 11, 1, false⟩, ⟨2417, 2433, 512, 44, 11, 1, false⟩,
   ⟨2433, 2449, 512, 44, 10, 1, false⟩, ⟨2449, 2465, 512, 44, 10, 1, false⟩,
   ⟨2465, 2497, 512, 44, 12, 1, false⟩]
private theorem m5b_09a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_09a_pPos m5b_09a_pNeg m5b_09a_pPosCol m5b_09a_pNegCol
      1018 1021 2570 2575 2000 2 48 1 2497 512 1729 512 m5b_09a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od2_g0_44 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_09a_od2_g0 :
    OnRect 1018 1021 2570 2575 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_09a_alpha 48 1 2
        1729 512 2497 512) :=
  m5b_09a_gOddSeg 2 1729 512 (by decide) 2497 512 (by decide)
    m5b_09a_od2_g0_boxes rfl m5b_09a_od2_g0_ok

private theorem m5b_09a_od3_g0_0 :
    m5b_09a_odBoxOk 3
      ⟨4247, 4311, 1024, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_1 :
    m5b_09a_odBoxOk 3
      ⟨4311, 4343, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_2 :
    m5b_09a_odBoxOk 3
      ⟨4343, 4375, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_3 :
    m5b_09a_odBoxOk 3
      ⟨4375, 4407, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_4 :
    m5b_09a_odBoxOk 3
      ⟨4407, 4439, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_5 :
    m5b_09a_odBoxOk 3
      ⟨4439, 4471, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_6 :
    m5b_09a_odBoxOk 3
      ⟨4471, 4503, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_7 :
    m5b_09a_odBoxOk 3
      ⟨4503, 4535, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_8 :
    m5b_09a_odBoxOk 3
      ⟨4535, 4567, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_9 :
    m5b_09a_odBoxOk 3
      ⟨4567, 4599, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_10 :
    m5b_09a_odBoxOk 3
      ⟨4599, 4631, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_11 :
    m5b_09a_odBoxOk 3
      ⟨4631, 4647, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_12 :
    m5b_09a_odBoxOk 3
      ⟨4647, 4663, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_13 :
    m5b_09a_odBoxOk 3
      ⟨4663, 4695, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_14 :
    m5b_09a_odBoxOk 3
      ⟨4695, 4727, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_15 :
    m5b_09a_odBoxOk 3
      ⟨4727, 4759, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_16 :
    m5b_09a_odBoxOk 3
      ⟨4759, 4791, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_17 :
    m5b_09a_odBoxOk 3
      ⟨4791, 4823, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_18 :
    m5b_09a_odBoxOk 3
      ⟨4823, 4855, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_19 :
    m5b_09a_odBoxOk 3
      ⟨4855, 4887, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_20 :
    m5b_09a_odBoxOk 3
      ⟨4887, 4919, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_21 :
    m5b_09a_odBoxOk 3
      ⟨4919, 4951, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od3_g0_22 :
    m5b_09a_odBoxOk 3
      ⟨4951, 4983, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_09a_od3_g0_boxes : List OddFastBox :=
  [⟨4247, 4311, 1024, 44, 13, 4, true⟩, ⟨4311, 4343, 1024, 44, 11, 1, true⟩,
   ⟨4343, 4375, 1024, 44, 11, 1, true⟩, ⟨4375, 4407, 1024, 44, 11, 1, true⟩,
   ⟨4407, 4439, 1024, 44, 12, 1, true⟩, ⟨4439, 4471, 1024, 44, 12, 1, true⟩,
   ⟨4471, 4503, 1024, 44, 12, 1, true⟩, ⟨4503, 4535, 1024, 44, 12, 1, true⟩,
   ⟨4535, 4567, 1024, 44, 12, 1, true⟩, ⟨4567, 4599, 1024, 44, 12, 1, true⟩,
   ⟨4599, 4631, 1024, 44, 12, 1, true⟩, ⟨4631, 4647, 1024, 44, 11, 1, false⟩,
   ⟨4647, 4663, 1024, 44, 11, 1, false⟩, ⟨4663, 4695, 1024, 44, 15, 1, false⟩,
   ⟨4695, 4727, 1024, 44, 13, 1, false⟩, ⟨4727, 4759, 1024, 44, 13, 1, false⟩,
   ⟨4759, 4791, 1024, 44, 12, 1, false⟩, ⟨4791, 4823, 1024, 44, 11, 1, false⟩,
   ⟨4823, 4855, 1024, 44, 11, 1, false⟩, ⟨4855, 4887, 1024, 44, 11, 1, false⟩,
   ⟨4887, 4919, 1024, 44, 11, 1, false⟩, ⟨4919, 4951, 1024, 44, 10, 1, false⟩,
   ⟨4951, 4983, 1024, 44, 10, 1, false⟩]
private theorem m5b_09a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_09a_pPos m5b_09a_pNeg m5b_09a_pPosCol m5b_09a_pNegCol
      1018 1021 2570 2575 2000 3 48 1 4983 1024 4247 1024 m5b_09a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od3_g0_22 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_09a_od3_g0 :
    OnRect 1018 1021 2570 2575 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_09a_alpha 48 1 3
        4247 1024 4983 1024) :=
  m5b_09a_gOddSeg 3 4247 1024 (by decide) 4983 1024 (by decide)
    m5b_09a_od3_g0_boxes rfl m5b_09a_od3_g0_ok

private theorem m5b_09a_od4_g0_0 :
    m5b_09a_odBoxOk 4
      ⟨3047, 3060, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od4_g0_1 :
    m5b_09a_odBoxOk 4
      ⟨3060, 3073, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od4_g0_2 :
    m5b_09a_odBoxOk 4
      ⟨3073, 3086, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od4_g0_3 :
    m5b_09a_odBoxOk 4
      ⟨3086, 3099, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od4_g0_4 :
    m5b_09a_odBoxOk 4
      ⟨3099, 3112, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od4_g0_5 :
    m5b_09a_odBoxOk 4
      ⟨3112, 3125, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od4_g0_6 :
    m5b_09a_odBoxOk 4
      ⟨3125, 3138, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_09a_od4_g0_7 :
    m5b_09a_odBoxOk 4
      ⟨3138, 3151, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_09a_od4_g0_boxes : List OddFastBox :=
  [⟨3047, 3060, 512, 43, 10, 1, false⟩, ⟨3060, 3073, 512, 43, 11, 1, false⟩,
   ⟨3073, 3086, 512, 42, 11, 1, false⟩, ⟨3086, 3099, 512, 42, 11, 1, false⟩,
   ⟨3099, 3112, 512, 42, 11, 1, false⟩, ⟨3112, 3125, 512, 42, 11, 1, false⟩,
   ⟨3125, 3138, 512, 42, 10, 1, false⟩, ⟨3138, 3151, 512, 42, 10, 1, false⟩]
private theorem m5b_09a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_09a_pPos m5b_09a_pNeg m5b_09a_pPosCol m5b_09a_pNegCol
      1018 1021 2570 2575 2000 4 48 1 3151 512 3047 512 m5b_09a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_09a_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_09a_od4_g0 :
    OnRect 1018 1021 2570 2575 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_09a_alpha 48 1 4
        3047 512 3151 512) :=
  m5b_09a_gOddSeg 4 3047 512 (by decide) 3151 512 (by decide)
    m5b_09a_od4_g0_boxes rfl m5b_09a_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
