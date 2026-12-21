/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiA04abCore

/-!
# Tile-level gap boxes for `m7bbha_04ab` (windows the parent `pcp121` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7bbha_04ab_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7bbha_04ab_m11 m7bbha_04ab_m12 m7bbha_04ab_m22
      m7bbha_04ab_m11Col m7bbha_04ab_m12Col m7bbha_04ab_m22Col
      m7bbha_04ab_hsI m7bbha_04ab_hσI m7bbha_04ab_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4114 4120 10890 10905 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7bbha_04ab_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bbha_04ab_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7bbha_04ab_m11 m7bbha_04ab_m12 m7bbha_04ab_m22
    m7bbha_04ab_m11Col m7bbha_04ab_m12Col m7bbha_04ab_m22Col
    (by decide) (by decide) (by decide) m7bbha_04ab_mat_ok
    m7bbha_04ab_m11Col_ok m7bbha_04ab_m12Col_ok m7bbha_04ab_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7bbha_04ab_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7bbha_04ab_pPos m7bbha_04ab_pNeg
      m7bbha_04ab_pPosCol m7bbha_04ab_pNegCol
      4114 4120 10890 10905 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4114 4120 10890 10905 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbha_04ab_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7bbha_04ab_δ0I.Mem s35_scale
      (((10890 + 10905 - (4114 + 4120) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7bbha_04ab_hδI.Mem s35_scale
      (((10905 - 10890 + (4120 - 4114) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bbha_04ab_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bbha_04ab_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7bbha_04ab_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7bbha_04ab_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bbha_04ab_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7bbha_04ab_psi_ok
    m7bbha_04ab_pPosCol_ok m7bbha_04ab_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7bbha_04ab_od2_g0_0 :
    m7bbha_04ab_odBoxOk 2
      ⟨7514, 7541, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_1 :
    m7bbha_04ab_odBoxOk 2
      ⟨7541, 7568, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_2 :
    m7bbha_04ab_odBoxOk 2
      ⟨7568, 7595, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_3 :
    m7bbha_04ab_odBoxOk 2
      ⟨7595, 7622, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_4 :
    m7bbha_04ab_odBoxOk 2
      ⟨7622, 7649, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_5 :
    m7bbha_04ab_odBoxOk 2
      ⟨7649, 7676, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_6 :
    m7bbha_04ab_odBoxOk 2
      ⟨7676, 7703, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_7 :
    m7bbha_04ab_odBoxOk 2
      ⟨7703, 7730, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_8 :
    m7bbha_04ab_odBoxOk 2
      ⟨7730, 7757, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_9 :
    m7bbha_04ab_odBoxOk 2
      ⟨7757, 7784, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_10 :
    m7bbha_04ab_odBoxOk 2
      ⟨7784, 7811, 2048, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_11 :
    m7bbha_04ab_odBoxOk 2
      ⟨7811, 7838, 2048, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_12 :
    m7bbha_04ab_odBoxOk 2
      ⟨7838, 7865, 2048, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_13 :
    m7bbha_04ab_odBoxOk 2
      ⟨7865, 7892, 2048, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_14 :
    m7bbha_04ab_odBoxOk 2
      ⟨7892, 7919, 2048, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_15 :
    m7bbha_04ab_odBoxOk 2
      ⟨7919, 7946, 2048, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_16 :
    m7bbha_04ab_odBoxOk 2
      ⟨7946, 7973, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_17 :
    m7bbha_04ab_odBoxOk 2
      ⟨7973, 8000, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_18 :
    m7bbha_04ab_odBoxOk 2
      ⟨8000, 8027, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_19 :
    m7bbha_04ab_odBoxOk 2
      ⟨8027, 8054, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_20 :
    m7bbha_04ab_odBoxOk 2
      ⟨8054, 8081, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_21 :
    m7bbha_04ab_odBoxOk 2
      ⟨8081, 8108, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_22 :
    m7bbha_04ab_odBoxOk 2
      ⟨8108, 8135, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_23 :
    m7bbha_04ab_odBoxOk 2
      ⟨8135, 8162, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_24 :
    m7bbha_04ab_odBoxOk 2
      ⟨8162, 8189, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_25 :
    m7bbha_04ab_odBoxOk 2
      ⟨8189, 8216, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_26 :
    m7bbha_04ab_odBoxOk 2
      ⟨8216, 8243, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_27 :
    m7bbha_04ab_odBoxOk 2
      ⟨8243, 8270, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_28 :
    m7bbha_04ab_odBoxOk 2
      ⟨8270, 8297, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_29 :
    m7bbha_04ab_odBoxOk 2
      ⟨8297, 8324, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_30 :
    m7bbha_04ab_odBoxOk 2
      ⟨8324, 8351, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_31 :
    m7bbha_04ab_odBoxOk 2
      ⟨8351, 8378, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_32 :
    m7bbha_04ab_odBoxOk 2
      ⟨8378, 8405, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_33 :
    m7bbha_04ab_odBoxOk 2
      ⟨8405, 8432, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_34 :
    m7bbha_04ab_odBoxOk 2
      ⟨8432, 8459, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_35 :
    m7bbha_04ab_odBoxOk 2
      ⟨8459, 8486, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_36 :
    m7bbha_04ab_odBoxOk 2
      ⟨8486, 8513, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_37 :
    m7bbha_04ab_odBoxOk 2
      ⟨8513, 8540, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_38 :
    m7bbha_04ab_odBoxOk 2
      ⟨8540, 8567, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_39 :
    m7bbha_04ab_odBoxOk 2
      ⟨8567, 8594, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_40 :
    m7bbha_04ab_odBoxOk 2
      ⟨8594, 8621, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_41 :
    m7bbha_04ab_odBoxOk 2
      ⟨8621, 8648, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_42 :
    m7bbha_04ab_odBoxOk 2
      ⟨17296, 17323, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_43 :
    m7bbha_04ab_odBoxOk 2
      ⟨17323, 17350, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_44 :
    m7bbha_04ab_odBoxOk 2
      ⟨17350, 17377, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_45 :
    m7bbha_04ab_odBoxOk 2
      ⟨17377, 17404, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_46 :
    m7bbha_04ab_odBoxOk 2
      ⟨17404, 17431, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_47 :
    m7bbha_04ab_odBoxOk 2
      ⟨17431, 17458, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_48 :
    m7bbha_04ab_odBoxOk 2
      ⟨17458, 17485, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_49 :
    m7bbha_04ab_odBoxOk 2
      ⟨17485, 17512, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_50 :
    m7bbha_04ab_odBoxOk 2
      ⟨17512, 17539, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_51 :
    m7bbha_04ab_odBoxOk 2
      ⟨17539, 17566, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_52 :
    m7bbha_04ab_odBoxOk 2
      ⟨17566, 17593, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_53 :
    m7bbha_04ab_odBoxOk 2
      ⟨17593, 17620, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_54 :
    m7bbha_04ab_odBoxOk 2
      ⟨17620, 17647, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_55 :
    m7bbha_04ab_odBoxOk 2
      ⟨17647, 17674, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_56 :
    m7bbha_04ab_odBoxOk 2
      ⟨17674, 17701, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_57 :
    m7bbha_04ab_odBoxOk 2
      ⟨17701, 17728, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_58 :
    m7bbha_04ab_odBoxOk 2
      ⟨17728, 17755, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_59 :
    m7bbha_04ab_odBoxOk 2
      ⟨17755, 17782, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_60 :
    m7bbha_04ab_odBoxOk 2
      ⟨8891, 8918, 2048, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_61 :
    m7bbha_04ab_odBoxOk 2
      ⟨8918, 8945, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_62 :
    m7bbha_04ab_odBoxOk 2
      ⟨8945, 8972, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_63 :
    m7bbha_04ab_odBoxOk 2
      ⟨8972, 8999, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_64 :
    m7bbha_04ab_odBoxOk 2
      ⟨8999, 9026, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_65 :
    m7bbha_04ab_odBoxOk 2
      ⟨9026, 9053, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_66 :
    m7bbha_04ab_odBoxOk 2
      ⟨9053, 9080, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_67 :
    m7bbha_04ab_odBoxOk 2
      ⟨9080, 9107, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_68 :
    m7bbha_04ab_odBoxOk 2
      ⟨9107, 9134, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_69 :
    m7bbha_04ab_odBoxOk 2
      ⟨9134, 9161, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_70 :
    m7bbha_04ab_odBoxOk 2
      ⟨9161, 9188, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_71 :
    m7bbha_04ab_odBoxOk 2
      ⟨9188, 9215, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od2_g0_72 :
    m7bbha_04ab_odBoxOk 2
      ⟨9215, 9242, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m7bbha_04ab_od2_g0_boxes : List OddFastBox :=
  [⟨7514, 7541, 2048, 45, 13, 1, false⟩, ⟨7541, 7568, 2048, 45, 13, 1, false⟩,
   ⟨7568, 7595, 2048, 45, 13, 1, false⟩, ⟨7595, 7622, 2048, 45, 13, 1, false⟩,
   ⟨7622, 7649, 2048, 45, 14, 1, false⟩, ⟨7649, 7676, 2048, 45, 14, 1, false⟩,
   ⟨7676, 7703, 2048, 45, 14, 1, false⟩, ⟨7703, 7730, 2048, 45, 14, 1, false⟩,
   ⟨7730, 7757, 2048, 45, 14, 1, false⟩, ⟨7757, 7784, 2048, 45, 14, 1, false⟩,
   ⟨7784, 7811, 2048, 45, 15, 1, false⟩, ⟨7811, 7838, 2048, 45, 15, 1, false⟩,
   ⟨7838, 7865, 2048, 45, 15, 1, false⟩, ⟨7865, 7892, 2048, 45, 15, 1, false⟩,
   ⟨7892, 7919, 2048, 45, 15, 1, false⟩, ⟨7919, 7946, 2048, 45, 15, 1, false⟩,
   ⟨7946, 7973, 2048, 45, 14, 1, false⟩, ⟨7973, 8000, 2048, 45, 14, 1, false⟩,
   ⟨8000, 8027, 2048, 45, 14, 1, false⟩, ⟨8027, 8054, 2048, 45, 14, 1, false⟩,
   ⟨8054, 8081, 2048, 45, 14, 1, false⟩, ⟨8081, 8108, 2048, 45, 14, 1, false⟩,
   ⟨8108, 8135, 2048, 45, 14, 1, false⟩, ⟨8135, 8162, 2048, 45, 14, 1, false⟩,
   ⟨8162, 8189, 2048, 45, 14, 1, false⟩, ⟨8189, 8216, 2048, 45, 14, 1, false⟩,
   ⟨8216, 8243, 2048, 44, 14, 1, false⟩, ⟨8243, 8270, 2048, 44, 14, 1, false⟩,
   ⟨8270, 8297, 2048, 44, 14, 1, false⟩, ⟨8297, 8324, 2048, 44, 14, 1, false⟩,
   ⟨8324, 8351, 2048, 44, 14, 1, false⟩, ⟨8351, 8378, 2048, 44, 14, 1, false⟩,
   ⟨8378, 8405, 2048, 44, 14, 1, false⟩, ⟨8405, 8432, 2048, 44, 14, 1, false⟩,
   ⟨8432, 8459, 2048, 44, 15, 1, false⟩, ⟨8459, 8486, 2048, 44, 15, 1, false⟩,
   ⟨8486, 8513, 2048, 44, 15, 1, false⟩, ⟨8513, 8540, 2048, 44, 15, 1, false⟩,
   ⟨8540, 8567, 2048, 44, 15, 1, false⟩, ⟨8567, 8594, 2048, 44, 15, 1, false⟩,
   ⟨8594, 8621, 2048, 44, 15, 1, false⟩, ⟨8621, 8648, 2048, 44, 16, 1, false⟩,
   ⟨17296, 17323, 4096, 50, 14, 1, false⟩, ⟨17323, 17350, 4096, 50, 14, 1, false⟩,
   ⟨17350, 17377, 4096, 50, 14, 1, false⟩, ⟨17377, 17404, 4096, 50, 14, 1, false⟩,
   ⟨17404, 17431, 4096, 50, 14, 1, false⟩, ⟨17431, 17458, 4096, 50, 14, 1, false⟩,
   ⟨17458, 17485, 4096, 50, 14, 1, false⟩, ⟨17485, 17512, 4096, 50, 14, 1, false⟩,
   ⟨17512, 17539, 4096, 50, 14, 1, false⟩, ⟨17539, 17566, 4096, 50, 14, 1, false⟩,
   ⟨17566, 17593, 4096, 50, 14, 1, false⟩, ⟨17593, 17620, 4096, 50, 14, 1, false⟩,
   ⟨17620, 17647, 4096, 50, 14, 1, false⟩, ⟨17647, 17674, 4096, 50, 14, 1, false⟩,
   ⟨17674, 17701, 4096, 50, 14, 1, false⟩, ⟨17701, 17728, 4096, 50, 14, 1, false⟩,
   ⟨17728, 17755, 4096, 50, 14, 1, false⟩, ⟨17755, 17782, 4096, 50, 14, 1, false⟩,
   ⟨8891, 8918, 2048, 44, 17, 1, false⟩, ⟨8918, 8945, 2048, 44, 16, 1, false⟩,
   ⟨8945, 8972, 2048, 44, 15, 1, false⟩, ⟨8972, 8999, 2048, 44, 15, 1, false⟩,
   ⟨8999, 9026, 2048, 44, 15, 1, false⟩, ⟨9026, 9053, 2048, 44, 14, 1, false⟩,
   ⟨9053, 9080, 2048, 44, 14, 1, false⟩, ⟨9080, 9107, 2048, 44, 13, 1, false⟩,
   ⟨9107, 9134, 2048, 44, 13, 1, false⟩, ⟨9134, 9161, 2048, 44, 13, 1, false⟩,
   ⟨9161, 9188, 2048, 44, 13, 1, false⟩, ⟨9188, 9215, 2048, 44, 13, 1, false⟩,
   ⟨9215, 9242, 2048, 44, 13, 1, false⟩]
private theorem m7bbha_04ab_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbha_04ab_pPos m7bbha_04ab_pNeg m7bbha_04ab_pPosCol m7bbha_04ab_pNegCol
      4114 4120 10890 10905 8000 2 48 1 9242 2048 7514 2048 m7bbha_04ab_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od2_g0_72 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbha_04ab_od2_g0 :
    OnRect 4114 4120 10890 10905 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbha_04ab_alpha 48 1 2
        7514 2048 9242 2048) :=
  m7bbha_04ab_gOddSeg 2 7514 2048 (by decide) 9242 2048 (by decide)
    m7bbha_04ab_od2_g0_boxes rfl m7bbha_04ab_od2_g0_ok

private theorem m7bbha_04ab_od3_g0_0 :
    m7bbha_04ab_odBoxOk 3
      ⟨4576, 4591, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_1 :
    m7bbha_04ab_odBoxOk 3
      ⟨4591, 4606, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_2 :
    m7bbha_04ab_odBoxOk 3
      ⟨4606, 4621, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_3 :
    m7bbha_04ab_odBoxOk 3
      ⟨9242, 9257, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_4 :
    m7bbha_04ab_odBoxOk 3
      ⟨9257, 9272, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_5 :
    m7bbha_04ab_odBoxOk 3
      ⟨9272, 9287, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_6 :
    m7bbha_04ab_odBoxOk 3
      ⟨9287, 9302, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_7 :
    m7bbha_04ab_odBoxOk 3
      ⟨9302, 9317, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_8 :
    m7bbha_04ab_odBoxOk 3
      ⟨9317, 9332, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_9 :
    m7bbha_04ab_odBoxOk 3
      ⟨9332, 9347, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_10 :
    m7bbha_04ab_odBoxOk 3
      ⟨9347, 9362, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_11 :
    m7bbha_04ab_odBoxOk 3
      ⟨9362, 9377, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_12 :
    m7bbha_04ab_odBoxOk 3
      ⟨9377, 9392, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_13 :
    m7bbha_04ab_odBoxOk 3
      ⟨9392, 9407, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_14 :
    m7bbha_04ab_odBoxOk 3
      ⟨9407, 9422, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_15 :
    m7bbha_04ab_odBoxOk 3
      ⟨9422, 9437, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_16 :
    m7bbha_04ab_odBoxOk 3
      ⟨9437, 9452, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_17 :
    m7bbha_04ab_odBoxOk 3
      ⟨9452, 9467, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_18 :
    m7bbha_04ab_odBoxOk 3
      ⟨9467, 9482, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_19 :
    m7bbha_04ab_odBoxOk 3
      ⟨4741, 4756, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_20 :
    m7bbha_04ab_odBoxOk 3
      ⟨4756, 4771, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_21 :
    m7bbha_04ab_odBoxOk 3
      ⟨4771, 4786, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_22 :
    m7bbha_04ab_odBoxOk 3
      ⟨4786, 4801, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_23 :
    m7bbha_04ab_odBoxOk 3
      ⟨4801, 4816, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_24 :
    m7bbha_04ab_odBoxOk 3
      ⟨4816, 4831, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_25 :
    m7bbha_04ab_odBoxOk 3
      ⟨4831, 4846, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_26 :
    m7bbha_04ab_odBoxOk 3
      ⟨4846, 4861, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_27 :
    m7bbha_04ab_odBoxOk 3
      ⟨4861, 4876, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_28 :
    m7bbha_04ab_odBoxOk 3
      ⟨4876, 4891, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_29 :
    m7bbha_04ab_odBoxOk 3
      ⟨4891, 4906, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_30 :
    m7bbha_04ab_odBoxOk 3
      ⟨4906, 4921, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_31 :
    m7bbha_04ab_odBoxOk 3
      ⟨4921, 4936, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_32 :
    m7bbha_04ab_odBoxOk 3
      ⟨4936, 4951, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_33 :
    m7bbha_04ab_odBoxOk 3
      ⟨4951, 4966, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_34 :
    m7bbha_04ab_odBoxOk 3
      ⟨4966, 4981, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_35 :
    m7bbha_04ab_odBoxOk 3
      ⟨4981, 4996, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_36 :
    m7bbha_04ab_odBoxOk 3
      ⟨4996, 5011, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_37 :
    m7bbha_04ab_odBoxOk 3
      ⟨5011, 5026, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_38 :
    m7bbha_04ab_odBoxOk 3
      ⟨5026, 5041, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od3_g0_39 :
    m7bbha_04ab_odBoxOk 3
      ⟨5041, 5056, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m7bbha_04ab_od3_g0_boxes : List OddFastBox :=
  [⟨4576, 4591, 1024, 44, 14, 1, true⟩, ⟨4591, 4606, 1024, 44, 14, 1, true⟩,
   ⟨4606, 4621, 1024, 44, 14, 1, true⟩, ⟨9242, 9257, 2048, 50, 14, 1, false⟩,
   ⟨9257, 9272, 2048, 50, 14, 1, false⟩, ⟨9272, 9287, 2048, 50, 14, 1, false⟩,
   ⟨9287, 9302, 2048, 50, 14, 1, false⟩, ⟨9302, 9317, 2048, 50, 14, 1, false⟩,
   ⟨9317, 9332, 2048, 50, 14, 1, false⟩, ⟨9332, 9347, 2048, 50, 14, 1, false⟩,
   ⟨9347, 9362, 2048, 50, 14, 1, false⟩, ⟨9362, 9377, 2048, 50, 14, 1, false⟩,
   ⟨9377, 9392, 2048, 50, 14, 1, false⟩, ⟨9392, 9407, 2048, 50, 14, 1, false⟩,
   ⟨9407, 9422, 2048, 50, 14, 1, false⟩, ⟨9422, 9437, 2048, 50, 14, 1, false⟩,
   ⟨9437, 9452, 2048, 50, 14, 1, false⟩, ⟨9452, 9467, 2048, 50, 14, 1, false⟩,
   ⟨9467, 9482, 2048, 50, 14, 1, false⟩, ⟨4741, 4756, 1024, 44, 16, 1, false⟩,
   ⟨4756, 4771, 1024, 44, 16, 1, false⟩, ⟨4771, 4786, 1024, 44, 15, 1, false⟩,
   ⟨4786, 4801, 1024, 44, 15, 1, false⟩, ⟨4801, 4816, 1024, 44, 14, 1, false⟩,
   ⟨4816, 4831, 1024, 44, 14, 1, false⟩, ⟨4831, 4846, 1024, 44, 14, 1, false⟩,
   ⟨4846, 4861, 1024, 44, 14, 1, false⟩, ⟨4861, 4876, 1024, 44, 14, 1, false⟩,
   ⟨4876, 4891, 1024, 44, 14, 1, false⟩, ⟨4891, 4906, 1024, 44, 14, 1, false⟩,
   ⟨4906, 4921, 1024, 44, 14, 1, false⟩, ⟨4921, 4936, 1024, 44, 14, 1, false⟩,
   ⟨4936, 4951, 1024, 44, 14, 1, false⟩, ⟨4951, 4966, 1024, 44, 14, 1, false⟩,
   ⟨4966, 4981, 1024, 44, 13, 1, false⟩, ⟨4981, 4996, 1024, 44, 13, 1, false⟩,
   ⟨4996, 5011, 1024, 44, 13, 1, false⟩, ⟨5011, 5026, 1024, 44, 13, 1, false⟩,
   ⟨5026, 5041, 1024, 44, 13, 1, false⟩, ⟨5041, 5056, 1024, 44, 13, 1, false⟩]
private theorem m7bbha_04ab_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbha_04ab_pPos m7bbha_04ab_pNeg m7bbha_04ab_pPosCol m7bbha_04ab_pNegCol
      4114 4120 10890 10905 8000 3 48 1 5056 1024 4576 1024 m7bbha_04ab_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od3_g0_39 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbha_04ab_od3_g0 :
    OnRect 4114 4120 10890 10905 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbha_04ab_alpha 48 1 3
        4576 1024 5056 1024) :=
  m7bbha_04ab_gOddSeg 3 4576 1024 (by decide) 5056 1024 (by decide)
    m7bbha_04ab_od3_g0_boxes rfl m7bbha_04ab_od3_g0_ok

private theorem m7bbha_04ab_od4_g0_0 :
    m7bbha_04ab_odBoxOk 4
      ⟨6231, 6247, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od4_g0_1 :
    m7bbha_04ab_odBoxOk 4
      ⟨6247, 6263, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def m7bbha_04ab_od4_g0_boxes : List OddFastBox :=
  [⟨6231, 6247, 1024, 42, 15, 1, false⟩, ⟨6247, 6263, 1024, 42, 14, 1, false⟩]
private theorem m7bbha_04ab_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbha_04ab_pPos m7bbha_04ab_pNeg m7bbha_04ab_pPosCol m7bbha_04ab_pNegCol
      4114 4120 10890 10905 8000 4 48 1 6263 1024 6231 1024 m7bbha_04ab_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od4_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbha_04ab_od4_g0 :
    OnRect 4114 4120 10890 10905 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbha_04ab_alpha 48 1 4
        6231 1024 6263 1024) :=
  m7bbha_04ab_gOddSeg 4 6231 1024 (by decide) 6263 1024 (by decide)
    m7bbha_04ab_od4_g0_boxes rfl m7bbha_04ab_od4_g0_ok

private theorem m7bbha_04ab_od6_g0_0 :
    m7bbha_04ab_odBoxOk 6
      ⟨7853, 7861, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od6_g0_1 :
    m7bbha_04ab_odBoxOk 6
      ⟨7861, 7869, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od6_g0_2 :
    m7bbha_04ab_odBoxOk 6
      ⟨7869, 7877, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_od6_g0_3 :
    m7bbha_04ab_odBoxOk 6
      ⟨7877, 7885, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def m7bbha_04ab_od6_g0_boxes : List OddFastBox :=
  [⟨7853, 7861, 1024, 41, 13, 1, false⟩, ⟨7861, 7869, 1024, 41, 13, 1, false⟩,
   ⟨7869, 7877, 1024, 41, 13, 1, false⟩, ⟨7877, 7885, 1024, 41, 13, 1, false⟩]
private theorem m7bbha_04ab_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbha_04ab_pPos m7bbha_04ab_pNeg m7bbha_04ab_pPosCol m7bbha_04ab_pNegCol
      4114 4120 10890 10905 8000 6 48 1 7885 1024 7853 1024 m7bbha_04ab_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_04ab_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbha_04ab_od6_g0 :
    OnRect 4114 4120 10890 10905 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbha_04ab_alpha 48 1 6
        7853 1024 7885 1024) :=
  m7bbha_04ab_gOddSeg 6 7853 1024 (by decide) 7885 1024 (by decide)
    m7bbha_04ab_od6_g0_boxes rfl m7bbha_04ab_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
