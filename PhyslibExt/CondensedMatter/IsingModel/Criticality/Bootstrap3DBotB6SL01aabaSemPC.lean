/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabaIso
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP032
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabaCore
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabaGapPC

/-!
# Tile `b6sl_01aaba` from the parent continuum `pcp032` + tile gap boxes
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b6sl_01aaba_excluded_sem.{u, v} {ds de : ℝ}
    (hs0 : (82832 : ℝ) / 160000 ≤ ds) (hs1 : ds ≤ (82839 : ℝ) / 160000)
    (he0 : (223500 : ℝ) / 160000 ≤ de) (he1 : de ≤ (223520 : ℝ) / 160000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de := by
  have hδ0M : b6sl_01aaba_δ0I.Mem s35_scale
      (((223500 + 223520 - (82832 + 82839) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6sl_01aaba_hδI.Mem s35_scale
      (((223520 - 223500 + (82839 - 82832) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT :=
    checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses b6sl_01aaba_pmT_ok
  have hst :=
    checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses b6sl_01aaba_strip_ok
  have hddT :=
    checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6sl_01aaba_ddT_ok
  have hrpT :=
    checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6sl_01aaba_rpT_ok
  have hα : b6sl_01aaba_alpha = pcp032_alpha := by funext i; fin_cases i <;> rfl
  have b6sl_01aaba_od0_g0' := b6sl_01aaba_od0_g0
  rw [hα] at b6sl_01aaba_od0_g0'
  have b6sl_01aaba_od1_g0' := b6sl_01aaba_od1_g0
  rw [hα] at b6sl_01aaba_od1_g0'
  have b6sl_01aaba_od2_g0' := b6sl_01aaba_od2_g0
  rw [hα] at b6sl_01aaba_od2_g0'
  have b6sl_01aaba_od4_g0' := b6sl_01aaba_od4_g0
  rw [hα] at b6sl_01aaba_od4_g0'
  have hEs : OnRect 82832 82839 223500 223520 160000 (fun ds de => ∀ ℓ : ℕ, Even ℓ →
      EvenFromSem 11 (by decide) 10000000000000000000000000 pcp032_alpha 48 1 ℓ
        (if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)) 1 ds de) :=
    evenAllOn_of_spins (by decide) (by decide) 24 (by decide) fun idx hidx =>
    match idx with
    | 0 =>
      evenFromOn_start (aN := 192) (aD := 64) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev0_s0.mono (by decide))
        (evenFromOn_tail (aN := 3072) (aD := 64)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 1 =>
      evenFromOn_start (aN := 768) (aD := 256) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev2_s0.mono (by decide))
        (evenFromOn_tail (aN := 3072) (aD := 64)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 2 =>
      evenFromOn_start (aN := 1280) (aD := 256) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev4_s0.mono (by decide))
        (evenFromOn_tail (aN := 24576) (aD := 512)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 3 =>
      evenFromOn_start (aN := 1792) (aD := 256) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev6_s0.mono (by decide))
        (evenFromOn_tail (aN := 24576) (aD := 512)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 4 =>
      evenFromOn_start (aN := 2304) (aD := 256) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev8_s0.mono (by decide))
        (evenFromOn_tail (aN := 24576) (aD := 512)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 5 =>
      evenFromOn_start (aN := 176) (aD := 16) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev10_s0.mono (by decide))
        (evenFromOn_tail (aN := 768) (aD := 16)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 6 =>
      evenFromOn_start (aN := 104) (aD := 8) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev12_s0.mono (by decide))
        (evenFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 7 =>
      evenFromOn_start (aN := 120) (aD := 8) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev14_s0.mono (by decide))
        (evenFromOn_tail (aN := 768) (aD := 16)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 8 =>
      evenFromOn_start (aN := 136) (aD := 8) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev16_s0.mono (by decide))
        (evenFromOn_tail (aN := 768) (aD := 16)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 9 =>
      evenFromOn_start (aN := 76) (aD := 4) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev18_s0.mono (by decide))
        (evenFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 10 =>
      evenFromOn_start (aN := 84) (aD := 4) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev20_s0.mono (by decide))
        (evenFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 11 =>
      evenFromOn_start (aN := 92) (aD := 4) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev22_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 12 =>
      evenFromOn_start (aN := 100) (aD := 4) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev24_s0.mono (by decide))
        (evenFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 13 =>
      evenFromOn_start (aN := 54) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev26_s0.mono (by decide))
        (evenFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 14 =>
      evenFromOn_start (aN := 58) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev28_s0.mono (by decide))
        (evenFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 15 =>
      evenFromOn_start (aN := 62) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev30_s0.mono (by decide))
        (evenFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 16 =>
      evenFromOn_start (aN := 66) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev32_s0.mono (by decide))
        (evenFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 17 =>
      evenFromOn_start (aN := 70) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev34_s0.mono (by decide))
        (evenFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 18 =>
      evenFromOn_start (aN := 74) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev36_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 19 =>
      evenFromOn_start (aN := 78) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev38_s0.mono (by decide))
        (evenFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 20 =>
      evenFromOn_start (aN := 82) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev40_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 21 =>
      evenFromOn_start (aN := 86) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev42_s0.mono (by decide))
        (evenFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 22 =>
      evenFromOn_start (aN := 45) (aD := 1) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev44_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 23 =>
      evenFromOn_start (aN := 47) (aD := 1) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp032_ev46_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | _ + 24 => absurd hidx (by omega)
  have hOs : OnRect 82832 82839 223500 223520 160000 (fun ds de => ∀ ℓ : ℕ,
      OddFromSem 11 (by decide) 10000000000000000000000000 pcp032_alpha 48 1 ℓ
        (if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)) 1 ds de) :=
    oddAllOn_of_spins (by decide) 47 (by decide) fun ℓ hℓ =>
    match ℓ with
    | 0 =>
      oddFromOn_start (aN := 192) (aD := 64) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (b6sl_01aaba_od0_g0')
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od0_s0.mono (by decide))
        (oddFromOn_tail (aN := 6144) (aD := 128)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide))
        (by decide)
    | 1 =>
      oddFromOn_start (aN := 256) (aD := 128) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (b6sl_01aaba_od1_g0')
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od1_s0.mono (by decide))
        (oddFromOn_tail (aN := 6144) (aD := 128)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide))
        (by decide)
    | 2 =>
      oddFromOn_start (aN := 24) (aD := 8) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od2_s0.mono (by decide))
        (oddFromOn_cons (by decide) (by decide)
        (b6sl_01aaba_od2_g0')
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od2_s1.mono (by decide))
        (oddFromOn_tail (aN := 12288) (aD := 256)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide))
        (by decide))
        (by decide)
    | 3 =>
      oddFromOn_start (aN := 256) (aD := 64) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od3_s0.mono (by decide))
        (oddFromOn_tail (aN := 24576) (aD := 512)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 4 =>
      oddFromOn_start (aN := 80) (aD := 16) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od4_s0.mono (by decide))
        (oddFromOn_cons (by decide) (by decide)
        (b6sl_01aaba_od4_g0')
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od4_s1.mono (by decide))
        (oddFromOn_tail (aN := 98304) (aD := 2048)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide))
        (by decide))
        (by decide)
    | 5 =>
      oddFromOn_start (aN := 96) (aD := 16) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od5_s0.mono (by decide))
        (oddFromOn_tail (aN := 24576) (aD := 512)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 6 =>
      oddFromOn_start (aN := 112) (aD := 16) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od6_s0.mono (by decide))
        (oddFromOn_tail (aN := 12288) (aD := 256)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 7 =>
      oddFromOn_start (aN := 128) (aD := 16) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od7_s0.mono (by decide))
        (oddFromOn_tail (aN := 24576) (aD := 512)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 8 =>
      oddFromOn_start (aN := 72) (aD := 8) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od8_s0.mono (by decide))
        (oddFromOn_tail (aN := 1536) (aD := 32)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 9 =>
      oddFromOn_start (aN := 160) (aD := 16) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od9_s0.mono (by decide))
        (oddFromOn_tail (aN := 1536) (aD := 32)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 10 =>
      oddFromOn_start (aN := 88) (aD := 8) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od10_s0.mono (by decide))
        (oddFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 11 =>
      oddFromOn_start (aN := 96) (aD := 8) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od11_s0.mono (by decide))
        (oddFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 12 =>
      oddFromOn_start (aN := 52) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od12_s0.mono (by decide))
        (oddFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 13 =>
      oddFromOn_start (aN := 56) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od13_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 14 =>
      oddFromOn_start (aN := 60) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od14_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 15 =>
      oddFromOn_start (aN := 64) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od15_s0.mono (by decide))
        (oddFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 16 =>
      oddFromOn_start (aN := 68) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od16_s0.mono (by decide))
        (oddFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 17 =>
      oddFromOn_start (aN := 72) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od17_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 18 =>
      oddFromOn_start (aN := 76) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od18_s0.mono (by decide))
        (oddFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 19 =>
      oddFromOn_start (aN := 80) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od19_s0.mono (by decide))
        (oddFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 20 =>
      oddFromOn_start (aN := 84) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od20_s0.mono (by decide))
        (oddFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 21 =>
      oddFromOn_start (aN := 44) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od21_s0.mono (by decide))
        (oddFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 22 =>
      oddFromOn_start (aN := 92) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od22_s0.mono (by decide))
        (oddFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 23 =>
      oddFromOn_start (aN := 48) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od23_s0.mono (by decide))
        (oddFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 24 =>
      oddFromOn_start (aN := 50) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od24_s0.mono (by decide))
        (oddFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 25 =>
      oddFromOn_start (aN := 52) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od25_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 26 =>
      oddFromOn_start (aN := 54) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od26_s0.mono (by decide))
        (oddFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 27 =>
      oddFromOn_start (aN := 56) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od27_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 28 =>
      oddFromOn_start (aN := 58) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od28_s0.mono (by decide))
        (oddFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 29 =>
      oddFromOn_start (aN := 60) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od29_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 30 =>
      oddFromOn_start (aN := 62) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od30_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 31 =>
      oddFromOn_start (aN := 64) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od31_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 32 =>
      oddFromOn_start (aN := 66) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od32_s0.mono (by decide))
        (oddFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 33 =>
      oddFromOn_start (aN := 68) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od33_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 34 =>
      oddFromOn_start (aN := 70) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od34_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 35 =>
      oddFromOn_start (aN := 72) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od35_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 36 =>
      oddFromOn_start (aN := 74) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od36_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 37 =>
      oddFromOn_start (aN := 76) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od37_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 38 =>
      oddFromOn_start (aN := 78) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od38_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 39 =>
      oddFromOn_start (aN := 80) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od39_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 40 =>
      oddFromOn_start (aN := 82) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od40_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 41 =>
      oddFromOn_start (aN := 84) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od41_s0.mono (by decide))
        (oddFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 42 =>
      oddFromOn_start (aN := 86) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od42_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 43 =>
      oddFromOn_start (aN := 88) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od43_s0.mono (by decide))
        (oddFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 44 =>
      oddFromOn_start (aN := 90) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od44_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 45 =>
      oddFromOn_start (aN := 92) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od45_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 46 =>
      oddFromOn_start (aN := 94) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp032_od46_s0.mono (by decide))
        (oddFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | _ + 47 => absurd hℓ (by omega)
  rw [← hα] at hEs hOs
  exact not_isingMixedODE_on_rect_bi_fast_halfpole_schur_sem s35_scale 11 35 (by decide) (by decide)
    s35_sqrt2I_mem s35_roots_valid
    10000000000000000000000000 (by decide) b6sl_01aaba_alpha e11s35_eqTableW
    b6sl_01aaba_pmT b6sl_01aaba_rpT
    b6sl_01aaba_m11 b6sl_01aaba_m12 b6sl_01aaba_m22
      b6sl_01aaba_pPos b6sl_01aaba_pNeg
    b6sl_01aaba_m11Col b6sl_01aaba_m12Col b6sl_01aaba_m22Col
    b6sl_01aaba_pPosCol b6sl_01aaba_pNegCol
    82832 82839 223500 223520 160000 (by decide) (by decide) (by decide)
    (-2) 3200 48 3200 1 b6sl_01aaba_ws
    (by decide) (by decide) (by decide) (by decide) (by norm_num) rfl rfl
    24 48 2 2 false true
    e11s35_eqTableW_encloses hpmT hrpT b6sl_01aaba_mat_ok b6sl_01aaba_psi_ok
    b6sl_01aaba_m11Col_ok b6sl_01aaba_m12Col_ok b6sl_01aaba_m22Col_ok
    b6sl_01aaba_pPosCol_ok b6sl_01aaba_pNegCol_ok
    b6sl_01aaba_coneE_ok b6sl_01aaba_coneP_ok b6sl_01aaba_coneN_ok b6sl_01aaba_id_ok
    b6sl_01aaba_iso_ok hEs hOs
    (by push_cast; exact hs0) (by push_cast; exact hs1)
    (by push_cast; exact he0) (by push_cast; exact he1)


end Bootstrap3D
end Criticality
end Ising
end StatMech
