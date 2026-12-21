/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0204bbabaCore

/-!
# Tile-level gap boxes for `m9t02_04bbaba` (windows the parent `pcp015` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t02_04bbaba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t02_04bbaba_m11 m9t02_04bbaba_m12
        m9t02_04bbaba_m22
      m9t02_04bbaba_m11Col m9t02_04bbaba_m12Col m9t02_04bbaba_m22Col
      m9t02_04bbaba_hsI m9t02_04bbaba_hσI m9t02_04bbaba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4135 4136 11088 11089 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbaba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t02_04bbaba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t02_04bbaba_m11 m9t02_04bbaba_m12 m9t02_04bbaba_m22
    m9t02_04bbaba_m11Col m9t02_04bbaba_m12Col m9t02_04bbaba_m22Col
    (by decide) (by decide) (by decide) m9t02_04bbaba_mat_ok
    m9t02_04bbaba_m11Col_ok m9t02_04bbaba_m12Col_ok m9t02_04bbaba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t02_04bbaba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t02_04bbaba_pPos m9t02_04bbaba_pNeg
      m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4135 4136 11088 11089 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbaba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t02_04bbaba_δ0I.Mem s35_scale
      (((11088 + 11089 - (4135 + 4136) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t02_04bbaba_hδI.Mem s35_scale
      (((11089 - 11088 + (4136 - 4135) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t02_04bbaba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t02_04bbaba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t02_04bbaba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t02_04bbaba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide)
      m9t02_04bbaba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t02_04bbaba_psi_ok
    m9t02_04bbaba_pPosCol_ok m9t02_04bbaba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t02_04bbaba_od0_g0_0 :
    m9t02_04bbaba_odBoxOk 0
      ⟨1749, 1751, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od0_g0_1 :
    m9t02_04bbaba_odBoxOk 0
      ⟨1751, 1753, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od0_g0_2 :
    m9t02_04bbaba_odBoxOk 0
      ⟨1753, 1755, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od0_g0_3 :
    m9t02_04bbaba_odBoxOk 0
      ⟨1755, 1757, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbaba_od0_g0_boxes : List OddFastBox :=
  [⟨1749, 1751, 256, 42, 12, 1, false⟩, ⟨1751, 1753, 256, 42, 12, 1, false⟩,
   ⟨1753, 1755, 256, 42, 12, 1, false⟩, ⟨1755, 1757, 256, 42, 12, 1, false⟩]
private theorem m9t02_04bbaba_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 0 48 1 1757 256 1749 256 m9t02_04bbaba_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od0_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbaba_od0_g0 :
    OnRect 4135 4136 11088 11089 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbaba_alpha 48 1 0
        1749 256 1757 256) :=
  m9t02_04bbaba_gOddSeg 0 1749 256 (by decide) 1757 256 (by decide)
    m9t02_04bbaba_od0_g0_boxes rfl m9t02_04bbaba_od0_g0_ok

private theorem m9t02_04bbaba_od2_g0_0 :
    m9t02_04bbaba_odBoxOk 2
      ⟨7984, 8013, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_1 :
    m9t02_04bbaba_odBoxOk 2
      ⟨8013, 8042, 2048, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_2 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16084, 16113, 4096, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_3 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16113, 16142, 4096, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_4 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16142, 16171, 4096, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_5 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16171, 16200, 4096, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_6 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16200, 16229, 4096, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_7 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16229, 16258, 4096, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_8 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16258, 16287, 4096, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_9 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16287, 16316, 4096, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_10 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16316, 16345, 4096, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_11 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16345, 16374, 4096, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_12 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16374, 16403, 4096, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_13 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16403, 16432, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_14 :
    m9t02_04bbaba_odBoxOk 2
      ⟨32864, 32893, 8192, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_15 :
    m9t02_04bbaba_odBoxOk 2
      ⟨32893, 32922, 8192, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_16 :
    m9t02_04bbaba_odBoxOk 2
      ⟨32922, 32951, 8192, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_17 :
    m9t02_04bbaba_odBoxOk 2
      ⟨32951, 32980, 8192, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_18 :
    m9t02_04bbaba_odBoxOk 2
      ⟨32980, 33009, 8192, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_19 :
    m9t02_04bbaba_odBoxOk 2
      ⟨33009, 33038, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_20 :
    m9t02_04bbaba_odBoxOk 2
      ⟨33038, 33067, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_21 :
    m9t02_04bbaba_odBoxOk 2
      ⟨33067, 33096, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_22 :
    m9t02_04bbaba_odBoxOk 2
      ⟨33096, 33125, 8192, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_23 :
    m9t02_04bbaba_odBoxOk 2
      ⟨33125, 33154, 8192, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_24 :
    m9t02_04bbaba_odBoxOk 2
      ⟨33154, 33183, 8192, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_25 :
    m9t02_04bbaba_odBoxOk 2
      ⟨33183, 33212, 8192, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_26 :
    m9t02_04bbaba_odBoxOk 2
      ⟨33212, 33241, 8192, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_27 :
    m9t02_04bbaba_odBoxOk 2
      ⟨33241, 33270, 8192, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_28 :
    m9t02_04bbaba_odBoxOk 2
      ⟨33270, 33299, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_29 :
    m9t02_04bbaba_odBoxOk 2
      ⟨33299, 33328, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_30 :
    m9t02_04bbaba_odBoxOk 2
      ⟨33328, 33357, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_31 :
    m9t02_04bbaba_odBoxOk 2
      ⟨33357, 33386, 8192, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_32 :
    m9t02_04bbaba_odBoxOk 2
      ⟨33386, 33415, 8192, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_33 :
    m9t02_04bbaba_odBoxOk 2
      ⟨33415, 33444, 8192, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_34 :
    m9t02_04bbaba_odBoxOk 2
      ⟨33444, 33473, 8192, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_35 :
    m9t02_04bbaba_odBoxOk 2
      ⟨33473, 33502, 8192, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_36 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16751, 16780, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_37 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16780, 16809, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_38 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16809, 16838, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_39 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16838, 16867, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_40 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16867, 16896, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_41 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16896, 16925, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_42 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16925, 16954, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_43 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16954, 16983, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_44 :
    m9t02_04bbaba_odBoxOk 2
      ⟨16983, 17012, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_45 :
    m9t02_04bbaba_odBoxOk 2
      ⟨17012, 17041, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_46 :
    m9t02_04bbaba_odBoxOk 2
      ⟨17041, 17070, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_47 :
    m9t02_04bbaba_odBoxOk 2
      ⟨17070, 17099, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_48 :
    m9t02_04bbaba_odBoxOk 2
      ⟨17099, 17128, 4096, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_49 :
    m9t02_04bbaba_odBoxOk 2
      ⟨17128, 17157, 4096, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_50 :
    m9t02_04bbaba_odBoxOk 2
      ⟨17157, 17186, 4096, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_51 :
    m9t02_04bbaba_odBoxOk 2
      ⟨8593, 8622, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_52 :
    m9t02_04bbaba_odBoxOk 2
      ⟨8622, 8651, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_53 :
    m9t02_04bbaba_odBoxOk 2
      ⟨8651, 8680, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_54 :
    m9t02_04bbaba_odBoxOk 2
      ⟨8680, 8709, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_55 :
    m9t02_04bbaba_odBoxOk 2
      ⟨8709, 8738, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_56 :
    m9t02_04bbaba_odBoxOk 2
      ⟨8738, 8767, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_57 :
    m9t02_04bbaba_odBoxOk 2
      ⟨8767, 8796, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_58 :
    m9t02_04bbaba_odBoxOk 2
      ⟨8796, 8825, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_59 :
    m9t02_04bbaba_odBoxOk 2
      ⟨8825, 8854, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_60 :
    m9t02_04bbaba_odBoxOk 2
      ⟨8854, 8883, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g0_61 :
    m9t02_04bbaba_odBoxOk 2
      ⟨8883, 8912, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbaba_od2_g0_boxes : List OddFastBox :=
  [⟨7984, 8013, 2048, 45, 14, 1, false⟩, ⟨8013, 8042, 2048, 45, 15, 1, false⟩,
   ⟨16084, 16113, 4096, 51, 13, 1, false⟩, ⟨16113, 16142, 4096, 51, 13, 1, false⟩,
   ⟨16142, 16171, 4096, 51, 13, 1, false⟩, ⟨16171, 16200, 4096, 51, 14, 1, false⟩,
   ⟨16200, 16229, 4096, 51, 14, 1, false⟩, ⟨16229, 16258, 4096, 51, 14, 1, false⟩,
   ⟨16258, 16287, 4096, 51, 14, 1, false⟩, ⟨16287, 16316, 4096, 51, 15, 1, false⟩,
   ⟨16316, 16345, 4096, 51, 15, 1, false⟩, ⟨16345, 16374, 4096, 51, 15, 1, false⟩,
   ⟨16374, 16403, 4096, 51, 16, 1, false⟩, ⟨16403, 16432, 4096, 50, 17, 1, false⟩,
   ⟨32864, 32893, 8192, 50, 15, 1, false⟩, ⟨32893, 32922, 8192, 50, 15, 1, false⟩,
   ⟨32922, 32951, 8192, 50, 15, 1, false⟩, ⟨32951, 32980, 8192, 50, 15, 1, false⟩,
   ⟨32980, 33009, 8192, 50, 15, 1, false⟩, ⟨33009, 33038, 8192, 50, 16, 1, false⟩,
   ⟨33038, 33067, 8192, 50, 16, 1, false⟩, ⟨33067, 33096, 8192, 50, 16, 1, false⟩,
   ⟨33096, 33125, 8192, 50, 17, 1, false⟩, ⟨33125, 33154, 8192, 50, 17, 1, false⟩,
   ⟨33154, 33183, 8192, 50, 17, 1, false⟩, ⟨33183, 33212, 8192, 50, 17, 1, false⟩,
   ⟨33212, 33241, 8192, 50, 17, 1, false⟩, ⟨33241, 33270, 8192, 50, 17, 1, false⟩,
   ⟨33270, 33299, 8192, 50, 16, 1, false⟩, ⟨33299, 33328, 8192, 50, 16, 1, false⟩,
   ⟨33328, 33357, 8192, 50, 16, 1, false⟩, ⟨33357, 33386, 8192, 50, 15, 1, false⟩,
   ⟨33386, 33415, 8192, 50, 15, 1, false⟩, ⟨33415, 33444, 8192, 50, 15, 1, false⟩,
   ⟨33444, 33473, 8192, 50, 15, 1, false⟩, ⟨33473, 33502, 8192, 50, 15, 1, false⟩,
   ⟨16751, 16780, 4096, 50, 17, 1, false⟩, ⟨16780, 16809, 4096, 50, 16, 1, false⟩,
   ⟨16809, 16838, 4096, 50, 15, 1, false⟩, ⟨16838, 16867, 4096, 50, 15, 1, false⟩,
   ⟨16867, 16896, 4096, 50, 15, 1, false⟩, ⟨16896, 16925, 4096, 50, 15, 1, false⟩,
   ⟨16925, 16954, 4096, 50, 15, 1, false⟩, ⟨16954, 16983, 4096, 50, 14, 1, false⟩,
   ⟨16983, 17012, 4096, 50, 14, 1, false⟩, ⟨17012, 17041, 4096, 50, 14, 1, false⟩,
   ⟨17041, 17070, 4096, 50, 14, 1, false⟩, ⟨17070, 17099, 4096, 50, 14, 1, false⟩,
   ⟨17099, 17128, 4096, 50, 13, 1, false⟩, ⟨17128, 17157, 4096, 50, 13, 1, false⟩,
   ⟨17157, 17186, 4096, 50, 13, 1, false⟩, ⟨8593, 8622, 2048, 44, 15, 1, false⟩,
   ⟨8622, 8651, 2048, 44, 15, 1, false⟩, ⟨8651, 8680, 2048, 44, 15, 1, false⟩,
   ⟨8680, 8709, 2048, 44, 14, 1, false⟩, ⟨8709, 8738, 2048, 44, 14, 1, false⟩,
   ⟨8738, 8767, 2048, 44, 14, 1, false⟩, ⟨8767, 8796, 2048, 44, 14, 1, false⟩,
   ⟨8796, 8825, 2048, 44, 13, 1, false⟩, ⟨8825, 8854, 2048, 44, 13, 1, false⟩,
   ⟨8854, 8883, 2048, 44, 13, 1, false⟩, ⟨8883, 8912, 2048, 44, 13, 1, false⟩]
private theorem m9t02_04bbaba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 2 48 1 8912 2048 7984 2048 m9t02_04bbaba_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g0_61 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbaba_od2_g0 :
    OnRect 4135 4136 11088 11089 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbaba_alpha 48 1 2
        7984 2048 8912 2048) :=
  m9t02_04bbaba_gOddSeg 2 7984 2048 (by decide) 8912 2048 (by decide)
    m9t02_04bbaba_od2_g0_boxes rfl m9t02_04bbaba_od2_g0_ok

private theorem m9t02_04bbaba_od2_g1_0 :
    m9t02_04bbaba_odBoxOk 2
      ⟨4934, 4951, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_1 :
    m9t02_04bbaba_odBoxOk 2
      ⟨4951, 4968, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_2 :
    m9t02_04bbaba_odBoxOk 2
      ⟨4968, 4985, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_3 :
    m9t02_04bbaba_odBoxOk 2
      ⟨4985, 5002, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_4 :
    m9t02_04bbaba_odBoxOk 2
      ⟨5002, 5019, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_5 :
    m9t02_04bbaba_odBoxOk 2
      ⟨5019, 5036, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_6 :
    m9t02_04bbaba_odBoxOk 2
      ⟨5036, 5053, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_7 :
    m9t02_04bbaba_odBoxOk 2
      ⟨5053, 5070, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_8 :
    m9t02_04bbaba_odBoxOk 2
      ⟨5070, 5087, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_9 :
    m9t02_04bbaba_odBoxOk 2
      ⟨5087, 5104, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_10 :
    m9t02_04bbaba_odBoxOk 2
      ⟨5104, 5121, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_11 :
    m9t02_04bbaba_odBoxOk 2
      ⟨5121, 5138, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_12 :
    m9t02_04bbaba_odBoxOk 2
      ⟨5138, 5155, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_13 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10310, 10327, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_14 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10327, 10344, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_15 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10344, 10361, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_16 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10361, 10378, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_17 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10378, 10395, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_18 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10395, 10412, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_19 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10412, 10429, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_20 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10429, 10446, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_21 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10446, 10463, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_22 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10463, 10480, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_23 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10480, 10497, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_24 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10497, 10514, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_25 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10514, 10531, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_26 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10531, 10548, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_27 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10548, 10565, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_28 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10565, 10582, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_29 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10582, 10599, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_30 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10599, 10616, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_31 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10616, 10633, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_32 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10633, 10650, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_33 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10650, 10667, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_34 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10667, 10684, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_35 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10684, 10701, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_36 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10701, 10735, 2048, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_37 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10735, 10769, 2048, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_38 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10769, 10803, 2048, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_39 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10803, 10837, 2048, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_40 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10837, 10871, 2048, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_41 :
    m9t02_04bbaba_odBoxOk 2
      ⟨10871, 10905, 2048, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_42 :
    m9t02_04bbaba_odBoxOk 2
      ⟨21810, 21861, 4096, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od2_g1_43 :
    m9t02_04bbaba_odBoxOk 2
      ⟨21861, 21912, 4096, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbaba_od2_g1_boxes : List OddFastBox :=
  [⟨4934, 4951, 1024, 44, 13, 1, false⟩, ⟨4951, 4968, 1024, 44, 14, 1, false⟩,
   ⟨4968, 4985, 1024, 44, 14, 1, false⟩, ⟨4985, 5002, 1024, 44, 14, 1, false⟩,
   ⟨5002, 5019, 1024, 44, 14, 1, false⟩, ⟨5019, 5036, 1024, 44, 14, 1, false⟩,
   ⟨5036, 5053, 1024, 44, 14, 1, false⟩, ⟨5053, 5070, 1024, 44, 14, 1, false⟩,
   ⟨5070, 5087, 1024, 44, 15, 1, false⟩, ⟨5087, 5104, 1024, 44, 15, 1, false⟩,
   ⟨5104, 5121, 1024, 44, 15, 1, false⟩, ⟨5121, 5138, 1024, 43, 15, 1, false⟩,
   ⟨5138, 5155, 1024, 43, 15, 1, false⟩, ⟨10310, 10327, 2048, 43, 13, 1, false⟩,
   ⟨10327, 10344, 2048, 43, 13, 1, false⟩, ⟨10344, 10361, 2048, 43, 13, 1, false⟩,
   ⟨10361, 10378, 2048, 43, 13, 1, false⟩, ⟨10378, 10395, 2048, 43, 13, 1, false⟩,
   ⟨10395, 10412, 2048, 43, 13, 1, false⟩, ⟨10412, 10429, 2048, 43, 13, 1, false⟩,
   ⟨10429, 10446, 2048, 43, 13, 1, false⟩, ⟨10446, 10463, 2048, 43, 13, 1, false⟩,
   ⟨10463, 10480, 2048, 43, 13, 1, false⟩, ⟨10480, 10497, 2048, 43, 13, 1, false⟩,
   ⟨10497, 10514, 2048, 43, 13, 1, false⟩, ⟨10514, 10531, 2048, 43, 13, 1, false⟩,
   ⟨10531, 10548, 2048, 43, 13, 1, false⟩, ⟨10548, 10565, 2048, 43, 13, 1, false⟩,
   ⟨10565, 10582, 2048, 43, 13, 1, false⟩, ⟨10582, 10599, 2048, 43, 13, 1, false⟩,
   ⟨10599, 10616, 2048, 43, 13, 1, false⟩, ⟨10616, 10633, 2048, 43, 13, 1, false⟩,
   ⟨10633, 10650, 2048, 43, 13, 1, false⟩, ⟨10650, 10667, 2048, 43, 13, 1, false⟩,
   ⟨10667, 10684, 2048, 43, 13, 1, false⟩, ⟨10684, 10701, 2048, 43, 13, 1, false⟩,
   ⟨10701, 10735, 2048, 43, 15, 1, false⟩, ⟨10735, 10769, 2048, 43, 15, 1, false⟩,
   ⟨10769, 10803, 2048, 43, 15, 1, false⟩, ⟨10803, 10837, 2048, 43, 14, 1, false⟩,
   ⟨10837, 10871, 2048, 43, 14, 1, false⟩, ⟨10871, 10905, 2048, 43, 14, 1, false⟩,
   ⟨21810, 21861, 4096, 43, 13, 1, false⟩, ⟨21861, 21912, 4096, 43, 13, 1, false⟩]
private theorem m9t02_04bbaba_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 2 48 1 21912 4096 4934 1024 m9t02_04bbaba_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od2_g1_43 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbaba_od2_g1 :
    OnRect 4135 4136 11088 11089 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbaba_alpha 48 1 2
        4934 1024 21912 4096) :=
  m9t02_04bbaba_gOddSeg 2 4934 1024 (by decide) 21912 4096 (by decide)
    m9t02_04bbaba_od2_g1_boxes rfl m9t02_04bbaba_od2_g1_ok

private theorem m9t02_04bbaba_od3_g0_0 :
    m9t02_04bbaba_odBoxOk 3
      ⟨512, 513, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g0_1 :
    m9t02_04bbaba_odBoxOk 3
      ⟨513, 514, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private def m9t02_04bbaba_od3_g0_boxes : List OddFastBox :=
  [⟨512, 513, 128, 44, 14, 1, true⟩, ⟨513, 514, 128, 44, 13, 1, true⟩]
private theorem m9t02_04bbaba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 3 48 1 514 128 512 128 m9t02_04bbaba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbaba_od3_g0 :
    OnRect 4135 4136 11088 11089 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbaba_alpha 48 1 3
        512 128 514 128) :=
  m9t02_04bbaba_gOddSeg 3 512 128 (by decide) 514 128 (by decide)
    m9t02_04bbaba_od3_g0_boxes rfl m9t02_04bbaba_od3_g0_ok

private theorem m9t02_04bbaba_od3_g1_0 :
    m9t02_04bbaba_odBoxOk 3
      ⟨9216, 9233, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_1 :
    m9t02_04bbaba_odBoxOk 3
      ⟨9233, 9250, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_2 :
    m9t02_04bbaba_odBoxOk 3
      ⟨9250, 9267, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_3 :
    m9t02_04bbaba_odBoxOk 3
      ⟨9267, 9284, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_4 :
    m9t02_04bbaba_odBoxOk 3
      ⟨18568, 18585, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_5 :
    m9t02_04bbaba_odBoxOk 3
      ⟨18585, 18602, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_6 :
    m9t02_04bbaba_odBoxOk 3
      ⟨18602, 18619, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_7 :
    m9t02_04bbaba_odBoxOk 3
      ⟨18619, 18636, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_8 :
    m9t02_04bbaba_odBoxOk 3
      ⟨18636, 18653, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_9 :
    m9t02_04bbaba_odBoxOk 3
      ⟨18653, 18670, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_10 :
    m9t02_04bbaba_odBoxOk 3
      ⟨18670, 18687, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_11 :
    m9t02_04bbaba_odBoxOk 3
      ⟨18687, 18704, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_12 :
    m9t02_04bbaba_odBoxOk 3
      ⟨18704, 18721, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_13 :
    m9t02_04bbaba_odBoxOk 3
      ⟨18721, 18738, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_14 :
    m9t02_04bbaba_odBoxOk 3
      ⟨18738, 18755, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_15 :
    m9t02_04bbaba_odBoxOk 3
      ⟨18755, 18772, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_16 :
    m9t02_04bbaba_odBoxOk 3
      ⟨37544, 37561, 8192, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_17 :
    m9t02_04bbaba_odBoxOk 3
      ⟨37561, 37578, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_18 :
    m9t02_04bbaba_odBoxOk 3
      ⟨37578, 37595, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_19 :
    m9t02_04bbaba_odBoxOk 3
      ⟨37595, 37612, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_20 :
    m9t02_04bbaba_odBoxOk 3
      ⟨37612, 37629, 8192, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_21 :
    m9t02_04bbaba_odBoxOk 3
      ⟨37629, 37646, 8192, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_22 :
    m9t02_04bbaba_odBoxOk 3
      ⟨37646, 37663, 8192, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_23 :
    m9t02_04bbaba_odBoxOk 3
      ⟨37663, 37680, 8192, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_24 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75360, 75377, 16384, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_25 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75377, 75394, 16384, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_26 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75394, 75411, 16384, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_27 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75411, 75428, 16384, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_28 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75428, 75445, 16384, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_29 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75445, 75462, 16384, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_30 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75462, 75479, 16384, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_31 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75479, 75496, 16384, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_32 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75496, 75513, 16384, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_33 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75513, 75530, 16384, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_34 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75530, 75547, 16384, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_35 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75547, 75581, 16384, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_36 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75581, 75615, 16384, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_37 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75615, 75649, 16384, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_38 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75649, 75683, 16384, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_39 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75683, 75717, 16384, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_40 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75717, 75751, 16384, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_41 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75751, 75785, 16384, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_42 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75785, 75819, 16384, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_43 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75819, 75887, 16384, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_44 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75887, 75955, 16384, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_45 :
    m9t02_04bbaba_odBoxOk 3
      ⟨75955, 76023, 16384, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_46 :
    m9t02_04bbaba_odBoxOk 3
      ⟨76023, 76091, 16384, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_47 :
    m9t02_04bbaba_odBoxOk 3
      ⟨76091, 76159, 16384, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_48 :
    m9t02_04bbaba_odBoxOk 3
      ⟨76159, 76227, 16384, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_49 :
    m9t02_04bbaba_odBoxOk 3
      ⟨76227, 76295, 16384, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_50 :
    m9t02_04bbaba_odBoxOk 3
      ⟨76295, 76363, 16384, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_51 :
    m9t02_04bbaba_odBoxOk 3
      ⟨76363, 76431, 16384, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_52 :
    m9t02_04bbaba_odBoxOk 3
      ⟨76431, 76567, 16384, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_53 :
    m9t02_04bbaba_odBoxOk 3
      ⟨76567, 76703, 16384, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_54 :
    m9t02_04bbaba_odBoxOk 3
      ⟨76703, 76839, 16384, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_55 :
    m9t02_04bbaba_odBoxOk 3
      ⟨76839, 76975, 16384, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_56 :
    m9t02_04bbaba_odBoxOk 3
      ⟨76975, 77111, 16384, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_57 :
    m9t02_04bbaba_odBoxOk 3
      ⟨77111, 77247, 16384, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_58 :
    m9t02_04bbaba_odBoxOk 3
      ⟨77247, 77383, 16384, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_59 :
    m9t02_04bbaba_odBoxOk 3
      ⟨77383, 77519, 16384, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_60 :
    m9t02_04bbaba_odBoxOk 3
      ⟨77519, 77655, 16384, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_61 :
    m9t02_04bbaba_odBoxOk 3
      ⟨77655, 77791, 16384, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_62 :
    m9t02_04bbaba_odBoxOk 3
      ⟨77791, 77927, 16384, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g1_63 :
    m9t02_04bbaba_odBoxOk 3
      ⟨77927, 78080, 16384, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbaba_od3_g1_boxes : List OddFastBox :=
  [⟨9216, 9233, 2048, 44, 14, 1, false⟩, ⟨9233, 9250, 2048, 44, 14, 1, false⟩,
   ⟨9250, 9267, 2048, 44, 15, 1, false⟩, ⟨9267, 9284, 2048, 44, 16, 1, false⟩,
   ⟨18568, 18585, 4096, 50, 14, 1, false⟩, ⟨18585, 18602, 4096, 50, 14, 1, false⟩,
   ⟨18602, 18619, 4096, 50, 14, 1, false⟩, ⟨18619, 18636, 4096, 50, 14, 1, false⟩,
   ⟨18636, 18653, 4096, 50, 14, 1, false⟩, ⟨18653, 18670, 4096, 50, 14, 1, false⟩,
   ⟨18670, 18687, 4096, 50, 15, 1, false⟩, ⟨18687, 18704, 4096, 50, 15, 1, false⟩,
   ⟨18704, 18721, 4096, 50, 15, 1, false⟩, ⟨18721, 18738, 4096, 50, 16, 1, false⟩,
   ⟨18738, 18755, 4096, 50, 16, 1, false⟩, ⟨18755, 18772, 4096, 50, 17, 1, false⟩,
   ⟨37544, 37561, 8192, 50, 15, 1, false⟩, ⟨37561, 37578, 8192, 50, 16, 1, false⟩,
   ⟨37578, 37595, 8192, 50, 16, 1, false⟩, ⟨37595, 37612, 8192, 50, 16, 1, false⟩,
   ⟨37612, 37629, 8192, 50, 16, 1, false⟩, ⟨37629, 37646, 8192, 50, 17, 1, false⟩,
   ⟨37646, 37663, 8192, 50, 17, 1, false⟩, ⟨37663, 37680, 8192, 50, 18, 1, false⟩,
   ⟨75360, 75377, 16384, 50, 17, 1, false⟩, ⟨75377, 75394, 16384, 50, 17, 1, false⟩,
   ⟨75394, 75411, 16384, 50, 17, 1, false⟩, ⟨75411, 75428, 16384, 50, 17, 1, false⟩,
   ⟨75428, 75445, 16384, 50, 17, 1, false⟩, ⟨75445, 75462, 16384, 50, 18, 1, false⟩,
   ⟨75462, 75479, 16384, 50, 18, 1, false⟩, ⟨75479, 75496, 16384, 50, 17, 1, false⟩,
   ⟨75496, 75513, 16384, 50, 17, 1, false⟩, ⟨75513, 75530, 16384, 50, 17, 1, false⟩,
   ⟨75530, 75547, 16384, 50, 17, 1, false⟩, ⟨75547, 75581, 16384, 50, 19, 1, false⟩,
   ⟨75581, 75615, 16384, 50, 18, 1, false⟩, ⟨75615, 75649, 16384, 50, 17, 1, false⟩,
   ⟨75649, 75683, 16384, 50, 16, 1, false⟩, ⟨75683, 75717, 16384, 50, 16, 1, false⟩,
   ⟨75717, 75751, 16384, 50, 16, 1, false⟩, ⟨75751, 75785, 16384, 50, 16, 1, false⟩,
   ⟨75785, 75819, 16384, 50, 16, 1, false⟩, ⟨75819, 75887, 16384, 50, 17, 1, false⟩,
   ⟨75887, 75955, 16384, 50, 16, 1, false⟩, ⟨75955, 76023, 16384, 50, 16, 1, false⟩,
   ⟨76023, 76091, 16384, 50, 15, 1, false⟩, ⟨76091, 76159, 16384, 50, 15, 1, false⟩,
   ⟨76159, 76227, 16384, 50, 15, 1, false⟩, ⟨76227, 76295, 16384, 50, 14, 1, false⟩,
   ⟨76295, 76363, 16384, 50, 14, 1, false⟩, ⟨76363, 76431, 16384, 50, 14, 1, false⟩,
   ⟨76431, 76567, 16384, 44, 16, 1, false⟩, ⟨76567, 76703, 16384, 44, 15, 1, false⟩,
   ⟨76703, 76839, 16384, 44, 15, 1, false⟩, ⟨76839, 76975, 16384, 44, 14, 1, false⟩,
   ⟨76975, 77111, 16384, 44, 14, 1, false⟩, ⟨77111, 77247, 16384, 44, 14, 1, false⟩,
   ⟨77247, 77383, 16384, 44, 14, 1, false⟩, ⟨77383, 77519, 16384, 44, 14, 1, false⟩,
   ⟨77519, 77655, 16384, 44, 13, 1, false⟩, ⟨77655, 77791, 16384, 44, 13, 1, false⟩,
   ⟨77791, 77927, 16384, 44, 13, 1, false⟩, ⟨77927, 78080, 16384, 44, 13, 1, false⟩]
private theorem m9t02_04bbaba_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 3 48 1 78080 16384 9216 2048 m9t02_04bbaba_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_59 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g1_63 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbaba_od3_g1 :
    OnRect 4135 4136 11088 11089 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbaba_alpha 48 1 3
        9216 2048 78080 16384) :=
  m9t02_04bbaba_gOddSeg 3 9216 2048 (by decide) 78080 16384 (by decide)
    m9t02_04bbaba_od3_g1_boxes rfl m9t02_04bbaba_od3_g1_ok

private theorem m9t02_04bbaba_od3_g2_0 :
    m9t02_04bbaba_odBoxOk 3
      ⟨2787, 2794, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g2_1 :
    m9t02_04bbaba_odBoxOk 3
      ⟨2794, 2801, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g2_2 :
    m9t02_04bbaba_odBoxOk 3
      ⟨2801, 2808, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g2_3 :
    m9t02_04bbaba_odBoxOk 3
      ⟨2808, 2815, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g2_4 :
    m9t02_04bbaba_odBoxOk 3
      ⟨2815, 2822, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g2_5 :
    m9t02_04bbaba_odBoxOk 3
      ⟨2822, 2829, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g2_6 :
    m9t02_04bbaba_odBoxOk 3
      ⟨2829, 2836, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_g2_7 :
    m9t02_04bbaba_odBoxOk 3
      ⟨2836, 2843, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbaba_od3_g2_boxes : List OddFastBox :=
  [⟨2787, 2794, 512, 43, 12, 1, false⟩, ⟨2794, 2801, 512, 43, 13, 1, false⟩,
   ⟨2801, 2808, 512, 43, 13, 1, false⟩, ⟨2808, 2815, 512, 43, 13, 1, false⟩,
   ⟨2815, 2822, 512, 43, 13, 1, false⟩, ⟨2822, 2829, 512, 43, 12, 1, false⟩,
   ⟨2829, 2836, 512, 43, 12, 1, false⟩, ⟨2836, 2843, 512, 43, 12, 1, false⟩]
private theorem m9t02_04bbaba_od3_g2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 3 48 1 2843 512 2787 512 m9t02_04bbaba_od3_g2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g2_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g2_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g2_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g2_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g2_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g2_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g2_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od3_g2_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbaba_od3_g2 :
    OnRect 4135 4136 11088 11089 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbaba_alpha 48 1 3
        2787 512 2843 512) :=
  m9t02_04bbaba_gOddSeg 3 2787 512 (by decide) 2843 512 (by decide)
    m9t02_04bbaba_od3_g2_boxes rfl m9t02_04bbaba_od3_g2_ok

private theorem m9t02_04bbaba_od4_g0_0 :
    m9t02_04bbaba_odBoxOk 4
      ⟨6241, 6249, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od4_g0_1 :
    m9t02_04bbaba_odBoxOk 4
      ⟨6249, 6257, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od4_g0_2 :
    m9t02_04bbaba_odBoxOk 4
      ⟨6257, 6265, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od4_g0_3 :
    m9t02_04bbaba_odBoxOk 4
      ⟨6265, 6273, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od4_g0_4 :
    m9t02_04bbaba_odBoxOk 4
      ⟨6273, 6281, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od4_g0_5 :
    m9t02_04bbaba_odBoxOk 4
      ⟨6281, 6289, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od4_g0_6 :
    m9t02_04bbaba_odBoxOk 4
      ⟨6289, 6305, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbaba_od4_g0_boxes : List OddFastBox :=
  [⟨6241, 6249, 1024, 42, 13, 1, false⟩, ⟨6249, 6257, 1024, 42, 13, 1, false⟩,
   ⟨6257, 6265, 1024, 42, 13, 1, false⟩, ⟨6265, 6273, 1024, 42, 13, 1, false⟩,
   ⟨6273, 6281, 1024, 42, 13, 1, false⟩, ⟨6281, 6289, 1024, 42, 13, 1, false⟩,
   ⟨6289, 6305, 1024, 42, 14, 1, false⟩]
private theorem m9t02_04bbaba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 4 48 1 6305 1024 6241 1024 m9t02_04bbaba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od4_g0_6 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbaba_od4_g0 :
    OnRect 4135 4136 11088 11089 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbaba_alpha 48 1 4
        6241 1024 6305 1024) :=
  m9t02_04bbaba_gOddSeg 4 6241 1024 (by decide) 6305 1024 (by decide)
    m9t02_04bbaba_od4_g0_boxes rfl m9t02_04bbaba_od4_g0_ok

private theorem m9t02_04bbaba_od5_g0_0 :
    m9t02_04bbaba_odBoxOk 5
      ⟨6560, 6567, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g0_1 :
    m9t02_04bbaba_odBoxOk 5
      ⟨6567, 6574, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g0_2 :
    m9t02_04bbaba_odBoxOk 5
      ⟨6574, 6581, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g0_3 :
    m9t02_04bbaba_odBoxOk 5
      ⟨6581, 6588, 1024, 48, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g0_4 :
    m9t02_04bbaba_odBoxOk 5
      ⟨13176, 13183, 2048, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g0_5 :
    m9t02_04bbaba_odBoxOk 5
      ⟨13183, 13190, 2048, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g0_6 :
    m9t02_04bbaba_odBoxOk 5
      ⟨13190, 13197, 2048, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g0_7 :
    m9t02_04bbaba_odBoxOk 5
      ⟨13197, 13204, 2048, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g0_8 :
    m9t02_04bbaba_odBoxOk 5
      ⟨13204, 13211, 2048, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g0_9 :
    m9t02_04bbaba_odBoxOk 5
      ⟨13211, 13218, 2048, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g0_10 :
    m9t02_04bbaba_odBoxOk 5
      ⟨13218, 13225, 2048, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g0_11 :
    m9t02_04bbaba_odBoxOk 5
      ⟨13225, 13239, 2048, 48, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g0_12 :
    m9t02_04bbaba_odBoxOk 5
      ⟨13239, 13253, 2048, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g0_13 :
    m9t02_04bbaba_odBoxOk 5
      ⟨13253, 13267, 2048, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g0_14 :
    m9t02_04bbaba_odBoxOk 5
      ⟨13267, 13281, 2048, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g0_15 :
    m9t02_04bbaba_odBoxOk 5
      ⟨13281, 13295, 2048, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g0_16 :
    m9t02_04bbaba_odBoxOk 5
      ⟨13295, 13309, 2048, 48, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g0_17 :
    m9t02_04bbaba_odBoxOk 5
      ⟨13309, 13337, 2048, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g0_18 :
    m9t02_04bbaba_odBoxOk 5
      ⟨13337, 13344, 2048, 48, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbaba_od5_g0_boxes : List OddFastBox :=
  [⟨6560, 6567, 1024, 48, 14, 1, true⟩, ⟨6567, 6574, 1024, 48, 14, 1, true⟩,
   ⟨6574, 6581, 1024, 48, 14, 1, true⟩, ⟨6581, 6588, 1024, 48, 16, 1, true⟩,
   ⟨13176, 13183, 2048, 48, 14, 1, true⟩, ⟨13183, 13190, 2048, 48, 15, 1, true⟩,
   ⟨13190, 13197, 2048, 48, 15, 1, true⟩, ⟨13197, 13204, 2048, 48, 15, 1, true⟩,
   ⟨13204, 13211, 2048, 48, 15, 1, true⟩, ⟨13211, 13218, 2048, 48, 15, 1, true⟩,
   ⟨13218, 13225, 2048, 48, 14, 1, true⟩, ⟨13225, 13239, 2048, 48, 17, 1, true⟩,
   ⟨13239, 13253, 2048, 48, 15, 1, true⟩, ⟨13253, 13267, 2048, 48, 14, 1, true⟩,
   ⟨13267, 13281, 2048, 48, 14, 1, true⟩, ⟨13281, 13295, 2048, 48, 14, 1, true⟩,
   ⟨13295, 13309, 2048, 48, 13, 1, true⟩, ⟨13309, 13337, 2048, 42, 16, 1, true⟩,
   ⟨13337, 13344, 2048, 48, 12, 1, false⟩]
private theorem m9t02_04bbaba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 5 48 1 13344 2048 6560 1024 m9t02_04bbaba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g0_18 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbaba_od5_g0 :
    OnRect 4135 4136 11088 11089 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbaba_alpha 48 1 5
        6560 1024 13344 2048) :=
  m9t02_04bbaba_gOddSeg 5 6560 1024 (by decide) 13344 2048 (by decide)
    m9t02_04bbaba_od5_g0_boxes rfl m9t02_04bbaba_od5_g0_ok

private theorem m9t02_04bbaba_od5_g1_0 :
    m9t02_04bbaba_odBoxOk 5
      ⟨7018, 7027, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_1 :
    m9t02_04bbaba_odBoxOk 5
      ⟨7027, 7036, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_2 :
    m9t02_04bbaba_odBoxOk 5
      ⟨7036, 7045, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_3 :
    m9t02_04bbaba_odBoxOk 5
      ⟨7045, 7054, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_4 :
    m9t02_04bbaba_odBoxOk 5
      ⟨14108, 14117, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_5 :
    m9t02_04bbaba_odBoxOk 5
      ⟨14117, 14126, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_6 :
    m9t02_04bbaba_odBoxOk 5
      ⟨14126, 14135, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_7 :
    m9t02_04bbaba_odBoxOk 5
      ⟨14135, 14144, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_8 :
    m9t02_04bbaba_odBoxOk 5
      ⟨14144, 14153, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_9 :
    m9t02_04bbaba_odBoxOk 5
      ⟨14153, 14162, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_10 :
    m9t02_04bbaba_odBoxOk 5
      ⟨14162, 14171, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_11 :
    m9t02_04bbaba_odBoxOk 5
      ⟨14171, 14180, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_12 :
    m9t02_04bbaba_odBoxOk 5
      ⟨14180, 14189, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_13 :
    m9t02_04bbaba_odBoxOk 5
      ⟨14189, 14198, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_14 :
    m9t02_04bbaba_odBoxOk 5
      ⟨14198, 14207, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_15 :
    m9t02_04bbaba_odBoxOk 5
      ⟨14207, 14216, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_16 :
    m9t02_04bbaba_odBoxOk 5
      ⟨14216, 14225, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_17 :
    m9t02_04bbaba_odBoxOk 5
      ⟨14225, 14234, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_18 :
    m9t02_04bbaba_odBoxOk 5
      ⟨14234, 14243, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_19 :
    m9t02_04bbaba_odBoxOk 5
      ⟨14243, 14252, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_20 :
    m9t02_04bbaba_odBoxOk 5
      ⟨7126, 7135, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_21 :
    m9t02_04bbaba_odBoxOk 5
      ⟨7135, 7144, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_22 :
    m9t02_04bbaba_odBoxOk 5
      ⟨7144, 7153, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_g1_23 :
    m9t02_04bbaba_odBoxOk 5
      ⟨7153, 7162, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbaba_od5_g1_boxes : List OddFastBox :=
  [⟨7018, 7027, 1024, 42, 13, 1, false⟩, ⟨7027, 7036, 1024, 42, 14, 1, false⟩,
   ⟨7036, 7045, 1024, 42, 14, 1, false⟩, ⟨7045, 7054, 1024, 42, 14, 1, false⟩,
   ⟨14108, 14117, 2048, 48, 13, 1, false⟩, ⟨14117, 14126, 2048, 48, 13, 1, false⟩,
   ⟨14126, 14135, 2048, 48, 14, 1, false⟩, ⟨14135, 14144, 2048, 48, 14, 1, false⟩,
   ⟨14144, 14153, 2048, 48, 14, 1, false⟩, ⟨14153, 14162, 2048, 48, 14, 1, false⟩,
   ⟨14162, 14171, 2048, 48, 14, 1, false⟩, ⟨14171, 14180, 2048, 48, 15, 1, false⟩,
   ⟨14180, 14189, 2048, 48, 15, 1, false⟩, ⟨14189, 14198, 2048, 48, 15, 1, false⟩,
   ⟨14198, 14207, 2048, 48, 15, 1, false⟩, ⟨14207, 14216, 2048, 48, 14, 1, false⟩,
   ⟨14216, 14225, 2048, 48, 14, 1, false⟩, ⟨14225, 14234, 2048, 48, 14, 1, false⟩,
   ⟨14234, 14243, 2048, 48, 14, 1, false⟩, ⟨14243, 14252, 2048, 48, 14, 1, false⟩,
   ⟨7126, 7135, 1024, 42, 16, 1, false⟩, ⟨7135, 7144, 1024, 42, 14, 1, false⟩,
   ⟨7144, 7153, 1024, 42, 13, 1, false⟩, ⟨7153, 7162, 1024, 42, 13, 1, false⟩]
private theorem m9t02_04bbaba_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 5 48 1 7162 1024 7018 1024 m9t02_04bbaba_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od5_g1_23 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbaba_od5_g1 :
    OnRect 4135 4136 11088 11089 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbaba_alpha 48 1 5
        7018 1024 7162 1024) :=
  m9t02_04bbaba_gOddSeg 5 7018 1024 (by decide) 7162 1024 (by decide)
    m9t02_04bbaba_od5_g1_boxes rfl m9t02_04bbaba_od5_g1_ok

private theorem m9t02_04bbaba_od6_g0_0 :
    m9t02_04bbaba_odBoxOk 6
      ⟨8025, 8033, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od6_g0_1 :
    m9t02_04bbaba_odBoxOk 6
      ⟨8033, 8041, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbaba_od6_g0_boxes : List OddFastBox :=
  [⟨8025, 8033, 1024, 41, 13, 1, false⟩, ⟨8033, 8041, 1024, 41, 13, 1, false⟩]
private theorem m9t02_04bbaba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 6 48 1 8041 1024 8025 1024 m9t02_04bbaba_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od6_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbaba_od6_g0 :
    OnRect 4135 4136 11088 11089 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbaba_alpha 48 1 6
        8025 1024 8041 1024) :=
  m9t02_04bbaba_gOddSeg 6 8025 1024 (by decide) 8041 1024 (by decide)
    m9t02_04bbaba_od6_g0_boxes rfl m9t02_04bbaba_od6_g0_ok

private theorem m9t02_04bbaba_od8_g0_0 :
    m9t02_04bbaba_odBoxOk 8
      ⟨1300, 1301, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od8_g0_1 :
    m9t02_04bbaba_odBoxOk 8
      ⟨1301, 1302, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od8_g0_2 :
    m9t02_04bbaba_odBoxOk 8
      ⟨1302, 1303, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od8_g0_3 :
    m9t02_04bbaba_odBoxOk 8
      ⟨1303, 1304, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbaba_od8_g0_boxes : List OddFastBox :=
  [⟨1300, 1301, 128, 38, 13, 1, false⟩, ⟨1301, 1302, 128, 38, 13, 1, false⟩,
   ⟨1302, 1303, 128, 38, 13, 1, false⟩, ⟨1303, 1304, 128, 38, 12, 1, false⟩]
private theorem m9t02_04bbaba_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 8 48 1 1304 128 1300 128 m9t02_04bbaba_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbaba_od8_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbaba_od8_g0 :
    OnRect 4135 4136 11088 11089 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbaba_alpha 48 1 8
        1300 128 1304 128) :=
  m9t02_04bbaba_gOddSeg 8 1300 128 (by decide) 1304 128 (by decide)
    m9t02_04bbaba_od8_g0_boxes rfl m9t02_04bbaba_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
